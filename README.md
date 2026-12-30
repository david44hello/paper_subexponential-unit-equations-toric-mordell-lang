# Breaking the Exponential Barrier for Unit Equations and Toric Mordell–Lang: Iterated Sumsets Are Near-Maximal

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/IYIMF.ADGMX  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25811316  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25148639  
**Hexagon Math:** https://hexagonmath.org/2612.01634

## Abstract

Building on the effective truncated Vojta inequality announced in the unrefereed December 2026 preprint of OpenAI, we prove effective subexponential upper bounds for unit and S-unit equations in arbitrarily many variables over number fields of bounded degree. For every n ≥ 2, d ≥ 1, and ε > 0, an n-variable unit equation over a number field of degree at most d has at most C(n, d, ε) exp(ε r) non-degenerate solutions in any rank-r multiplicative subgroup, improving the exponential bounds of Evertse, Schlickewei, and Schmidt across all n ≥ 2. As applications, we obtain effective subexponential uniform toric Mordell–Lang bounds for bounded-degree complex subvarieties meeting cosets of bounded-degree finite-rank subgroups, and show that positive sets in bounded-degree real fields with logarithmic multiplicative rank have near-maximal h-fold sumsets (h ≥ 2), contrasting with the growing-degree counterexamples of Bloom, Sawin, Schildkraut, and Zhelezov. The geometric input is an elementary relative Wronskian construction on fiber powers avoiding moduli theory and geometric exceptional loci.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_subexponential-unit-equations-toric-mordell-lang/tree/main/lean

## Contents

- `paper/subexponential_unit_equations_v3.pdf`: the paper (v3, 29 pages).
- `paper/subexponential_unit_equations_v3.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- Start with [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/README.md`](lean/README.md) for the exact scope of the partial Lean 4 formalization (preserved verbatim from `v2`).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 22:18:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982366** (`2026-12-30 22:24:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
