# Signed final-pass bound: certificate replay

This bundle contains source programs and exact tables for the Project S computer-assisted argument. See the [proof and evidence index](https://github.com/EternalYMZ/Three-pass-Shellsort-inversion-error/tree/main/research/janson-knuth) for the mathematical estimates, the original problem, and the separate Lean evidence.

Extract the archive into a new directory. From there, use Python 3.10 or newer with NumPy installed:

~~~sh
python -B verify_jk2_partition.py --work work
python -B work/jk_five_sources_2026-11-30/catalog.py
python -B verify_terminal.py --all-physical
python -B interlacing/verify.py
python -B interlacing/verify_reduction.py
~~~

The partition program reconstructs the disjoint gap inventory. The historical catalogue checks closures and saved estimates at intermediate stages. The terminal program checks the signs of all 1,899 real-interval scores, all 20 tail areas, the assignment of all 83 pairs, and regenerates the corresponding physical envelopes. The interlacing programs compare alternative exact descriptions of the physical distribution and check selected analytical inequalities.

Detailed regeneration commands for preceding stages are in the repository proof guide. Optional C-node checks require a C compiler with the specified integer support. The full upstream C-node regeneration is outside the recorded release replay. Every delivered payload file is identified by SHA-256 in the archive manifest.
