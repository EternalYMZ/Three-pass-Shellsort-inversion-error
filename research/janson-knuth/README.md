# The signed Janson–Knuth inequality

Take a uniform random permutation of $n$ distinct keys. Sort its gap-$h$ chains, then its gap-$g$ chains, and let $M_3$ count the successful shifts in the final gap-one insertion pass. The signed inequality is $\mathbb E M_3\le n\psi(h,g)$ for every $n\ge1$ and every ordered pair of positive coprime gaps. Here

$$
\psi(h,g)=\frac12\sum_{\ell=1}^{g-1}
\mathbb E\bigl|\operatorname{Bin}(h-1,\ell/g)-\lfloor h\ell/g\rfloor\bigr|.
$$

Project S has an internal computer-assisted argument covering both gap orders and all lengths. The full statement awaits external review and a single end-to-end Lean proof. The individual Lean theorems below use the actual uniform-input insertion count. [Janson and Knuth, §10](https://arxiv.org/pdf/cs/9608105v1#page=15) · [Coverage and signed-integral proof guide](coverage.md)

## Machine-checked statements

| Statement | Lean source and original kernel receipt |
|---|---|
| $h=2$ and every odd $g$, all lengths | [TwoFirstFinal](lean/sources/TwoFirstFinal.lean) · [receipt](lean/receipts/first-two.json) |
| $g=2$ and every odd $h$, all lengths | [OddTerminal](lean/sources/OddTerminal.lean) · [receipt](lean/receipts/second-two.json) |
| $g=3$ and every coprime $h\ge2$, strict for every $n\ge1$ | [ThreeStrict](lean/sources/ThreeStrict.lean) · [receipt](lean/receipts/ternary.json) |
| $n\le g$, or $h\ge2^{70}$ and $g\ge4$, with positive coprime gaps | [IdleSecondAll](lean/sources/IdleSecondAll.lean) · [UniversalRemainder](lean/sources/UniversalRemainder.lean) · [receipt](lean/receipts/universal.json) |
| Equivalence with the remaining domain, necessarily $3\le h<2^{70}$ and $4\le g<n$ | [UniversalRemainder](lean/sources/UniversalRemainder.lean) · [receipt](lean/receipts/universal.json) |
| Final 83 analytical pairs, conditional on the certified physical height or area inputs shown in each theorem | [Compact scale](lean/sources/ActualGrid.lean) · [Long arrays](lean/sources/ActualLong.lean) · [Physical high-clock tail and rank-area condition](lean/sources/PhysicalAssignedHeat.lean) |

The first, absolute-error conjecture has a full kernel proof from the executed last pass. The quantitative three-pass law and the separate global and noncoprime minima have formal $O(n^{5/4})$ errors. [First-error receipt](lean/receipts/first-error.json) · [Quantitative three-pass receipt](lean/receipts/quantitative-three-pass.json) · [P01 entry points](https://github.com/EternalYMZ/Optimal-mean-costs-of-three-pass-Shellsort/tree/f03e63288fade4470151e883aae44dfd6a7edf57/audit/p01-paper)

## Replay

- The [numerical release](https://github.com/EternalYMZ/Three-pass-Shellsort-inversion-error/releases/tag/jk2-audit-2026-12-05) contains deterministic checkers and input tables. The release replay regenerates all 83 terminal physical profiles, checks the compact and tail areas, and checks the disjoint parameter inventory. The earlier physical C-node tables are supplied with their source and individual replay entry points. [Numerical commands](numerical-replay.md)
- Use Python 3.11 or later to run `python replay_lean.py` from this directory. It compares the source bytes against all original receipt hashes. The [catalogue](lean/catalogue.json) lists the group names and their source files. To compile and export a group, add `--group universal --project PATH_TO_BUILT_P01 --bin PATH_TO_LEAN_BINARIES`. The P01 revision `d02645a` pins the base modules and Mathlib. The December 1 P01 revision `f03e632` has identical supporting modules. Build `Shellsort ReviewJK JKSign` with Lean 4.36.0 before replay. The binary directory also needs `leanexport`, `leanchecker`, and `nanoda_bin` for the two kernel checks.

## Analytical subfamilies

Write $n=mh+r$, $0\le r<h$. Proofs by complete phase groups cover $h=bg\pm1$, $b\ge1$, when $r$ is congruent to $0$ or $\pm1$ with the corresponding sign. They include the original experimental family $h=g^2+1,\ n=g^2h$. For odd $g$, the two-source remainder argument also covers $h=bg+2$ when $r\bmod g\in\{0,1,2\}$. These are analytical results with exact finite cross-checks. [Phase-group argument](phase-groups.md)
