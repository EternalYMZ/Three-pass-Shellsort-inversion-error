"""Validate recorded Lean sources and optionally replay one result in two kernels."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent / "lean"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
P01_BASE = "d02645adc1b0fecbd7f5044a4ce37dac732bf5de"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def validate(group):
    record = json.loads((HERE / group["receipt"]).read_bytes())
    roots = record.get("roots", record.get("declarations"))
    assert len(roots) == len(set(roots)) and roots
    assert set(record["transitive_axiom_whitelist"]) == set(AXIOMS)
    assert "Nanoda" in record["checkers"]
    assert any("empty" in c and "Lean" in c for c in record["checkers"])
    original = record.get("sources_sha256", record.get("source_hashes"))
    assert {Path(k).name: v for k, v in original.items()} == {
        name: row["sha256"] for name, row in group["sources"].items()
    }
    sources = {}
    for name, row in group["sources"].items():
        path = HERE / row["path"]
        if not path.resolve().is_relative_to(HERE.resolve()) or digest(path) != row["sha256"]:
            raise ValueError(f"Lean source differs from its receipt: {name}")
        sources[name] = path
    return record, roots, sources


def replay(group, checked, project, binaries, jobs):
    record, roots, sources = checked
    manifest = json.loads((project / "lake-manifest.json").read_bytes())
    mathlib = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    if mathlib != record.get("mathlib", record.get("mathlib_commit")):
        raise ValueError("Mathlib revision differs from the original proof")
    unchanged = subprocess.run(["git", "-C", str(project), "diff", "--quiet", P01_BASE,
                                "--", "Shellsort", "ReviewJK", "JKSign"], check=False)
    if unchanged.returncode:
        raise ValueError("Use the pinned P01 checkout or a revision with identical supporting sources")
    libraries = project / ".lake/build/lib/lean"
    if not (libraries / "JKSign/Physical.olean").is_file():
        raise FileNotFoundError("Build P01 before replay: lake exe cache get; lake build Shellsort ReviewJK JKSign")
    suffix = ".exe" if os.name == "nt" else ""

    def exe(name):
        return str(binaries / (name + suffix))

    with TemporaryDirectory(prefix="project-s-lean-") as folder:
        build = Path(folder)
        packages = project / ".lake/packages"
        env = dict(os.environ, PATH=os.pathsep.join([str(binaries), os.environ["PATH"]]),
                   LEAN_PATH=os.pathsep.join(map(str, [build, libraries, *(
                       pkg / ".lake/build/lib/lean" for pkg in sorted(packages.iterdir())
                   )])))

        def run(args):
            p = subprocess.run(args, cwd=build, env=env, text=True, encoding="utf-8",
                               errors="replace", capture_output=True)
            if p.returncode:
                raise RuntimeError(p.stdout + p.stderr)
            return p.stdout + p.stderr

        if "version 4.36.0," not in run([exe("lean"), "--version"]):
            raise ValueError("Use the Lean 4.36.0 toolchain")
        for name, path in sources.items():
            shutil.copyfile(path, build / name)
        dependencies = {}
        import_line = re.compile(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+([^\r\n]+)", re.M)
        for name, src in sources.items():
            deps = {m + ".lean" for row in import_line.findall(src.read_text("utf-8-sig"))
                    for m in row.split("--", 1)[0].split()}
            dependencies[name] = deps & sources.keys()

        def compile_source(name):
            output = run([exe("lean"), "-o", Path(name).with_suffix(".olean").name, name])
            if "error:" in output:
                raise RuntimeError(output)
            print("Built", name, flush=True)
            return output

        outputs = {}
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while dependencies:
                batch = [name for name, deps in dependencies.items() if deps <= outputs.keys()]
                if not batch:
                    raise ValueError("Circular local Lean dependencies")
                outputs.update(zip(batch, pool.map(compile_source, batch)))
                for name in batch:
                    del dependencies[name]
        report = outputs[group["module"] + ".lean"]
        for root in roots:
            m = re.search(re.escape(f"'{root}' depends on axioms: [") + r"([^]]*)\]", report)
            if m:
                if {a.strip() for a in m[1].split(",")} - set(AXIOMS):
                    raise ValueError(f"Unexpected axioms in {root}")
            elif f"'{root}' does not depend on any axioms" not in report:
                raise ValueError(f"Missing axiom line for {root}")
        export = build / "proof.ndjson"
        with export.open("wb") as stream:
            subprocess.run([exe("leanexport"), group["module"], "--", *roots],
                           cwd=build, env=env, stdout=stream, check=True)
        types = build / "types.txt"
        types.touch()
        config = build / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(export), "permitted_axioms": AXIOMS,
            "unpermitted_axiom_hard_error": True, "unsafe_permit_all_axioms": False,
            "nat_extension": True, "string_extension": True, "pp_declars": roots,
            "pp_output_path": str(types), "pp_options": {"proofs": False},
            "print_success_message": True,
        }), encoding="utf-8")
        independent = run([exe("nanoda_bin"), str(config)])
        assert "with no errors" in independent
        printed = types.read_text("utf-8")
        assert all("theorem " + root in printed for root in roots)
        run([exe("leanchecker"), "--from-export", str(export)])
        print(independent.strip())
        print("Both kernels accepted", len(roots), "roots. Export SHA-256:", digest(export))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--group", help="receipt name to replay")
    cli.add_argument("--project", type=lambda path: Path(path).resolve(), help="built P01 checkout")
    cli.add_argument("--bin", type=lambda path: Path(path).resolve(), help="Lean 4.36 and checker binaries")
    cli.add_argument("--jobs", type=int, default=3)
    args = cli.parse_args()
    catalogue = json.loads((HERE / "catalogue.json").read_bytes())
    validated = {}
    for label, group in catalogue.items():
        validated[label] = validate(group)
        print(f"{label}: {len(validated[label][1])} roots, source hashes verified", flush=True)
    if args.group:
        if args.group not in catalogue or not args.project or not args.bin:
            cli.error("Select a listed group and pass --project and --bin")
        replay(catalogue[args.group], validated[args.group], args.project, args.bin, args.jobs)
