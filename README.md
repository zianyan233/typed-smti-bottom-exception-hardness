# A Single Bottom Exception Makes Typed Max SMTI W[1]-Hard

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25122947.svg)](https://doi.org/10.5281/zenodo.25122947)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-4B5563)](lean/lean-toolchain)

**Research note.** In a typed marriage market, let each person move at most one acceptable candidate to the very bottom of their list. **Finding a maximum-cardinality weakly stable matching is W[1]-hard** in the total number of types. Already deciding whether everyone can be matched is W[1]-hard, even when only women use exceptions.

[Paper PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof in English](paper/proof.md) · [中文概要](paper/proof.zh-CN.md) · [Lean proof guide](AUDIT.md)

This resolves the bottom-of-list branch of [Dagstuhl Seminar 25342, §4.6, p.43](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue08/25342/DagRep.15.8.29/DagRep.15.8.29.pdf#page=15), identified as (1,Bottom)-Exception-Typed Max SMTI in [Meeks and Rastegari](https://arxiv.org/pdf/1708.04109#page=33). The parameter counts the given types on both sides. Ties and incomplete lists are allowed. A pair blocks only if **both** strictly prefer each other to their assignments.

The result rules out fixed-parameter tractability **unless FPT = W[1]**. It does not claim membership in W[1], NP-hardness at a fixed type count, or a classification when an exception is moved only within its own type.

## How the reduction works

A private low position picks one man from each group of options. A woman in a comparison channel may occupy a low position without blocking only if she has demoted the selected man of her own group. Give two selected options with labels $a,b$ exactly $M+a$ and $2M-b$ such supporters. Filling $3M$ low positions forces $a\ge b$. Reversing the roles forces equality.

The resulting instance encodes a $k$-clique with $19k^2$ types, independently of the graph size. All lists are nonempty and reciprocal, and every exceptional name was already acceptable. The construction uses no changes to the acceptability graph.

## What was checked

- [Main Lean theorem](lean/Reduction.lean): `Bottom.Graph.reduction` proves the reduction for every finite simple graph and $k\ge3$, the full-size threshold equivalence, a quota-existence statement, and the type and size bounds. The written proof handles trivial smaller targets, runtime and the use of [Downey and Fellows, Corollary 3.2](https://homepages.ecs.vuw.ac.nz/~downey/publications/2.pdf#page=14).
- [Kernel log](verification/kernel.log): 10 modules, 43 named theorems, exit 0. Only `propext`, `Classical.choice` and `Quot.sound` occur. [Run metadata](verification/kernel.json).
- [Exact Python](verification/verify_exact.py): 76 labelled graphs through order four, 355 reduced graph cases and a full instance with 5,994 people per side. The [pair checks](verification/exact.log) include a deliberate mismatch to test blocking detection.
- [Independent SAT audit](verification/audit_sat.py): 264 small unreduced market queries; 184 perfect matching witnesses replayed, 80 UNSAT proofs checked with DRAT-trim. [Counts](verification/sat-output.json). Finite tests are separate from the proof.

## Reproduce

With Git, Bash, Python 3.10+ and elan, from the repository root:

```bash
(cd lean && lake exe cache get)
bash verification/verify.sh
```

Alternatively use `bash verification/verify.sh /absolute/path/to/prebuilt/mathlib4` with the [pinned revision](lean/lake-manifest.json). The script compiles every local Lean module in a fresh directory, runs the exact Python checks and compares the new reports with the archived outputs. It writes logs to `verification/rerun/`. The independent SAT audit has [separate instructions](AUDIT.md#raw-sat-audit). To rebuild the paper run `(cd paper && pdflatex main.tex && pdflatex main.tex)`.

[Source screen](SCREEN.md) · [Result](RESULT.json) · [File checksums](SHA256SUMS) · [Citation](CITATION.cff) · [License](LICENSE)

Mathematical exploration, drafting and formalization were AI-assisted. This research note has not been peer reviewed and makes no claim of priority.
