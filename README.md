# Breaking the Exponential Barrier for Unit Equations and Toric Mordell–Lang: Iterated Sumsets Are Near-Maximal

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** v2 (First version: December 13, 2026; this version: December 17, 2026)

## Abstract

Building on the effective truncated Vojta inequality announced in the unrefereed December 2026 preprint of OpenAI, we prove effective subexponential upper bounds for unit and $S$-unit equations in arbitrarily many variables over number fields of bounded degree. For every $n \ge 2$, $d \ge 1$, and $\varepsilon > 0$, an $n$-variable unit equation over a number field of degree at most $d$ has at most $C(n, d, \varepsilon)\exp(\varepsilon r)$ non-degenerate solutions in any rank-$r$ multiplicative subgroup, improving the exponential bounds of Evertse, Schlickewei, and Schmidt across all $n \ge 2$. As applications, we obtain effective subexponential uniform toric Mordell–Lang bounds for bounded-degree complex subvarieties meeting cosets of bounded-degree finite-rank subgroups, and show that positive sets in bounded-degree real fields with logarithmic multiplicative rank have near-maximal $h$-fold sumsets ($h \ge 2$), contrasting with the growing-degree counterexamples of Bloom, Sawin, Schildkraut, and Zhelezov. The geometric input is an elementary relative Wronskian construction on fiber powers avoiding moduli theory and geometric exceptional loci. Elementary steps of the proofs are verified in Lean.

## Contents

- `paper_111-A_A_v2_524184cf.pdf` — compiled preprint PDF (29 pages).
- `paper_111-A_A_v2.tex` — standalone single-file LaTeX source (compiles cleanly with `pdflatex`).
- [`lean/`](lean/) — Lean 4 formalization (22 compared declarations; zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`). Start with [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md).
- [`comparator/`](comparator/) — Comparator challenge package.

## Links

- Zenodo (latest version): https://doi.org/10.5281/zenodo.25148639
- Hexagon Math: https://hexagonmath.org/2612.01634
- Version 1 (v1.03): https://github.com/david44hello/paper_subexponential-unit-equations-toric-mordell-lang/tree/v1.03

## License

The paper (PDF and LaTeX source): All rights reserved.  
The Lean formalization (`lean/`) and Comparator package (`comparator/`): Apache License 2.0 (see [`LICENSE`](LICENSE)).
