# Attribution and Third-Party Notices

Copyright (c) 2026 Mustafa Ahmed. Original Lean 4 formalizations, verification scripts, documentation, and preprint in this repository are licensed under the MIT License (see `LICENSE`).

This repository formalizes and analyzes publicly available incumbent constructions and benchmark specifications from the following upstream sources. Third-party constructions and benchmark datasets remain subject to their respective upstream attributions and licenses.

## 1. 4x4 Matrix Multiplication (`lean/matmult48`)

- **Dumas, Pernet, and Sedoglavic (2025):** The scaled matrices `u4`, `v4`, `w4`, `u12`, `v12`, and `w12` in `lean/matmult48/DenominatorObstruction.lean` are transcribed from the public rational rank-48 scheme at revision `510e8f34676108530798a4a862a8e7a537343981` of `jgdumas/plinopt` (Appendix A of arXiv:2506.13242).
- **Integer Rank-49 Control:** `lean/matmult48/Rank49.lean` certifies the 49-term integer scheme archived at revision `d1350dd84124e3a35c872ccc8a2a8345d713759a` of `dronperminov/FastMatrixMultiplication`.
- **Binary Rank-47 Seeds (cited in obstruction totals):** DeepMind AlphaTensor (`google-deepmind/alphatensor`, revision `1949163da3bef7e3eb268a3ac015fd1c2dbfc767`, Apache-2.0), Kauers and Moosbauer (`jakobmoosbauer/flips`, revision `e31a0a0f0d2577cee5da047ca7dcae0c61992e40`), and FastMatrixF2 (`big-brain-zaru/FastMatrixF2`, revision `5fd32f680acf2a7708ea6a2d40d10f7e7537957c`).

## 2. Eight-Dimensional Ternary Cap Sets (`lean/capset8`)

- **Romera-Paredes et al. (2024, FunSearch) and Few Shots P005:** The 512-point ternary cap encoded as a trie in `lean/capset8/FunSearch.lean` reproduces the published FunSearch 8D cap set (`google-deepmind/funsearch`, Apache-2.0) and matches the Few Shots P005 baseline (`few-shots/few-shots`, `problems/p005-cap-set-8d`).
- **Additional Baselines Cited in Analysis:** Yves Edel's 248-column projective matrix (496-cap), the Hill 112-cap product, and Matt Holden's 2026 higher-dimensional cap constructions (`holdenmatt/capset-constructions`, MIT License).

## 3. Covering Design C(15, 9, 7) (`lean/covering15_9_7`)

- **Kamal Fadlaoui and Philippe Galinier (2008, 2010):** The 270-block design in `lean/covering15_9_7/Incumbent.lean` represents the numerical block list of Kamal Fadlaoui and Philippe Galinier, *Covering designs constructed by using the TS-CD algorithm*, EPM-RT-2010-01 (2010), Table 1, decoded to zero-based 15-bit integer masks. Only the numerical block masks are included, not the text of the technical report.
- **Daniel Gordon, La Jolla Coverings Repository (LJCR):** Related dataset record archived at Zenodo (`https://doi.org/10.5281/zenodo.19735294` and v1.2.1 `https://zenodo.org/records/24119701`), Copyright (C) 2026 Daniel Gordon, Creative Commons Attribution 4.0 International (CC BY 4.0).
- **Few Shots P015:** Benchmark specification and baseline record (`few-shots/few-shots`, revision `c12acc4ec3ac4b5a70f29f1f665f17e75388535d`, `problems/p015-covering-15-9-7`).

## 4. AES S-Box Circuit Complexity (`lean/aes_sbox`)

- **NIST FIPS 197:** The AES S-box specification in `lean/aes_sbox/Checker.lean` and `lean/aes_sbox/Incumbent.lean` implements the standard finite-field inversion and affine map defined in NIST FIPS 197 (public domain U.S. federal standard).
- **Few Shots P008 Incumbent Circuit:** The 101-gate circuit in `lean/aes_sbox/Incumbent.lean` transcribes the verified public incumbent `chunfeng11221/aes101-nist-interface-resub` (PR #31, canonical hash `9371891b3eb422ac1514f067212a5c42d6f07d0a378deb37dad0941de7220093`) from `few-shots/few-shots` (revision `c12acc4ec3ac4b5a70f29f1f665f17e75388535d`, `problems/p008-aes-sbox-circuit`), which builds on the public NIST 104-gate circuit (`aes-sbox-a32-ad5-g104-gd30-xx72-5`) and prior Few Shots P008 improvements over the 106-gate Jain (2026) baseline.
