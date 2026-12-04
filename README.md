# Lean 4 Combinatorial Obstruction Certificates

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24837488.svg)](https://doi.org/10.5281/zenodo.24837488)

Mustafa Ahmed · Independent Researcher · December 4, 2026 · v1.0.0

Standalone Lean 4.36.0 kernel certificates (without Mathlib or `native_decide`) and documented structural obstruction results across four open combinatorial optimization problems: 4x4 integer matrix multiplication rank, eight-dimensional ternary cap sets (Few Shots P005), the covering design C(15, 9, 7) (Few Shots P015), and AES S-box Boolean circuit minimization over {AND, XOR, XNOR} (Few Shots P008).

[Preprint (PDF)](paper/main.pdf) · [LaTeX Source](paper/main.tex) · [Verification Script](verify_all.sh) · [Notices](NOTICE.md)

## Summary of Certified Incumbents and Structural Obstructions

| Problem | Public Incumbent & Target | Pure Lean 4.36.0 Kernel Certificate | Structural Obstruction Established | Explicit Scope Caveat |
| :--- | :--- | :--- | :--- | :--- |
| **4x4 Matrix Multiplication over Z** | Known scheme lengths: 49 over Z, 48 over Q (Dumas, Pernet, and Sedoglavic, `arXiv:2506.13242`). Target: integer rank 48. | [`DenominatorObstruction.lean`](lean/matmult48/DenominatorObstruction.lean), [`VerifyMatMult.lean`](lean/matmult48/VerifyMatMult.lean), [`Rank49.lean`](lean/matmult48/Rank49.lean) | Balanced trace product I_{4,12} = 1/4 (2-adic valuation -2) proves no rational or 2-adic sandwich isotropy in GL_4(Q_2)^3 plus term scaling clears denominators of 2 from the Dumas-Pernet-Sedoglavic scheme. Exhaustive dual certificates rule out all 13,860,441 labeled one-term, one-axis binary splits across 3 public rank-47 seeds (423 families). Zero mod-4 or mod-8 survivors across 78,335 tested binary arrays. | Does not rule out integer rank 48 globally. Lifts outside the pinned orbit already exist modulo 9 and 25 with a CRT solution modulo 225, while other rational orbits, deeper binary flip components, further lifting, and an integral rank-48 scheme remain open. |
| **Cap Sets in F_3^8** (Few Shots P005) | 512 points (FunSearch, Nature 2024). Target: 513 (upper bound 771, Versluis 2017). | [`Cap.lean`](lean/capset8/Cap.lean), [`FunSearch.lean`](lean/capset8/FunSearch.lean) (2,197 lines, trie proof of 512 distinct line-free points) | Full affine stabilizer has order 2,048 (BLISS, 7 generators, 48 orbits). Exhaustive integer branching across the full group (25 nodes), all 15 index-2 subgroups (669 nodes), and all 147 index-4 subgroups (34,911 nodes) gives restricted optimum 512, so any 513-cap retains at most 256 of the incumbent's 2,048 affine symmetries. Exact endpoint-charge bounds prove any distinct cap of size at least 512 deletes at least 11 incumbent points. Bounded search completed 4,534,752 GPU repairs (33,888 initial plus 4,500,864 continuation, best changed 509). | Does not prove 512 is optimal in F_3^8. A 513-cap deleting at least 11 incumbent points and retaining at most 256 incumbent symmetries (or using other affine symmetries) remains open. |
| **Covering Design C(15, 9, 7)** (Few Shots P015) | 270 blocks (Fadlaoui and Galinier, 2008 / 2010). Target: 269 (supported interval 225 to 270). | [`Coverage.lean`](lean/covering15_9_7/Coverage.lean), [`Incumbent.lean`](lean/covering15_9_7/Incumbent.lean) (bitset coverage of all 6,435 7-subsets by 270 distinct 9-subsets) | Exhaustive census of all 2,986 outsider pairs covering at least one incumbent private family and 111,272 relevant outsider triples proves any direct 269-block improvement from the incumbent must remove at least 5 blocks and add at least 4. From all 4 best single-block deletions (2 holes each), exhaustive BFS over fixed-size single-block exchanges exhausts 72 states at cap 2 and 8,409 states at cap 3 (72 two-hole and 8,337 three-hole states) with zero 1-hole or 0-hole states, proving every fixed-size single-block exchange path reaching at most 1 hole must first visit a state with at least 4 holes. | Constrains local exchanges, small trades, and tested group actions around the 270-block incumbent. Supplies no new global lower bound on C(15, 9, 7). |
| **AES S-Box Circuit** (Few Shots P008) | 101 gates (33 AND, 40 XOR, 28 XNOR, depth 44). Target: 100 gates. | [`Checker.lean`](lean/aes_sbox/Checker.lean), [`Incumbent.lean`](lean/aes_sbox/Incumbent.lean) (wiring, gate count 101, and exact agreement with GF(2^8) inversion plus affine map on all 256 bytes) | Every connected topologically convex cut of 1 to 6 gates (4,667 of 4,667) is ruled out for a 1-gate reduction using joint-observability screens and solver-reported CaDiCaL UNSAT decisions (without exported proof logs). Across 1,456,941 cuts of widths 5 to 14, 20,133 are ruled out (1,436,808 remain open). Exact exhaustive search over all 127 helper omission sets proves 16 gates are necessary and sufficient for the 4-input, 9-output nonlinear core (`g42` to `g55`, `g58`, `g59`) even with exact joint observability freedom (all 512 choices at input 0, 1 forced choice at each of the 15 nonzero inputs) and even with external wire `g29` supplied at zero cost (2,799,351,965 candidates). | Does not prove 101 gates is globally optimal. Cuts of widths 7 to 14 leave 1,436,808 open instances, and cross-layer reuse, alternate nonlinear cores, or general basis changes remain outside these restricted proofs. |

## Important Scope and Reproducibility Statement

None of the four campaigns proves global optimality for its underlying open problem. Instead, each pairs an independently kernel-checked Lean 4.36.0 certificate with exact finite-family obstruction results that eliminate broad classes of local edits, isotropy orbits, symmetry subgroups, and restricted resynthesis neighborhoods.

This release directly reproduces **all four standalone Lean 4.36.0 kernel certificates** via `./verify_all.sh` (9 Lean modules, 21 principal theorems). The external campaign enumerations, binary dual payloads, integer branch-and-bound logs, breadth-first exchange censuses, and CaDiCaL SAT programs summarized in [`paper/main.pdf`](paper/main.pdf) are not bundled among the tracked files of this repository, and the paper explicitly distinguishes kernel-checked theorems, solver-reported UNSAT decisions (without exported proof traces), and empirical bounded search counts.

## Repository Layout

- `lean/matmult48/`: Lean 4.36.0 project for the crossed-trace denominator obstruction (`DenominatorObstruction.lean`), general ring matrix-multiplication verifier (`VerifyMatMult.lean`), and certified integer rank-49 scheme (`Rank49.lean`).
- `lean/capset8/`: Lean 4.36.0 project for ternary cap-set trie soundness (`Cap.lean`) and the standalone 512-point FunSearch certificate (`FunSearch.lean`).
- `lean/covering15_9_7/`: Lean 4.36.0 project for 15-point bitset covering soundness (`Coverage.lean`) and the 270-block Fadlaoui-Galinier incumbent (`Incumbent.lean`).
- `lean/aes_sbox/`: Lean 4.36.0 project for straight-line circuit and FIPS 197 field definitions (`Checker.lean`) and the 101-gate incumbent certificate (`Incumbent.lean`).
- `paper/`: Camera-ready LaTeX source (`main.tex`) and compiled PDF (`main.pdf`).
- `verify_all.sh`: Sequential verification script that checks static source integrity, builds every module on a single thread, replays every `.olean` with `lake env leanchecker -v`, and enforces strict `#print axioms` checks (`propext`, `Classical.choice`, `Quot.sound` only).

## Reproducing the Lean 4.36.0 Certificates

With Lean 4.36.0, Lake, Bash, and Python 3.9 or later installed, run from the repository root:

```sh
./verify_all.sh
```

All four Lean projects use only Lean 4.36.0 and its bundled `Std` library, with no Mathlib dependency and no network downloads. The script forbids `sorry`, `admit`, `native_decide`, `axiom`, and `unsafe` outside comments, requires zero build warnings or errors, replays every module in a separate `leanchecker` process, and verifies that every principal theorem depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or no axioms).

## Attribution, License, and Citation

Original Lean 4 code, verification scripts, and preprint text are distributed under the MIT License ([`LICENSE`](LICENSE)). Third-party benchmark data and incumbent constructions retain their upstream attributions and licenses as documented in [`NOTICE.md`](NOTICE.md).

> Mustafa Ahmed (2026). *Formalized Incumbent Certificates and Structural Obstructions for Four Open Combinatorial Optimization Problems*. Version 1.0.0. Software and preprint. GitHub.

[Citation metadata](CITATION.cff) · [Zenodo metadata](.zenodo.json)
