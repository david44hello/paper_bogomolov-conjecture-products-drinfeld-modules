# A Bogomolov Theorem for Products of Drinfeld Modules of Arbitrary Ranks

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 17, 2026)  
**Preprint:** [Zenodo (v2): 10.5281/zenodo.25362487](https://doi.org/10.5281/zenodo.25362487) | [Zenodo (v1): 10.5281/zenodo.25361585](https://doi.org/10.5281/zenodo.25361585) | [Latest version: 10.5281/zenodo.25361584](https://doi.org/10.5281/zenodo.25361584)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/tree/v2/lean

## Abstract

Let A be the ring of functions on a smooth projective geometrically integral curve over 𝔽_q that are regular away from a fixed closed point ∞, let K be a finite extension of Frac(A), and let Φ = (φ₁, …, φ_g) be a finite product of Drinfeld A-modules over K (of generic characteristic) of arbitrary, possibly unequal, ranks r₁, …, r_g, acting on 𝔾_a^g and equipped with the sum ĥ of the canonical heights of Denis. We prove that an irreducible closed subvariety X ⊂ 𝔾_a^g over K̄ contains a Zariski-dense sequence of points P_n with ĥ(P_n) → 0 if and only if X = ζ + H, where ζ is a torsion point of Φ and H is a reduced connected algebraic subgroup in which the Φ-torsion points are Zariski-dense. This is an analogue of the Bogomolov conjecture for arbitrary finite products of Drinfeld modules; earlier work of Bosser and Scanlon covers powers of a single Drinfeld module and, by isogeny, products of pairwise isogenous ones. For unequal ranks, H need not be a Φ-submodule, as an example of Denis, worked out by Demangos, shows. We characterize these subgroups as follows. For a nonconstant t ∈ A, let S = (φ_{1,t^{c₁}}, …, φ_{g,t^{c_g}}) with c_i = lcm(r₁, …, r_g)/r_i, so that all components of S are additive polynomials of the same degree (the equal-degree action of Bosser). The subgroups H are exactly the reduced connected algebraic subgroups with S(H) = H; this class does not depend on t, and each such H splits as a product along the classes of coordinates whose ranks have the same prime-to-p part, where p is the characteristic of 𝔽_q. When all ranks are equal, they are exactly the reduced connected algebraic Φ-submodules. As consequences, we obtain a Manin–Mumford theorem for arbitrary finite products of Drinfeld modules (the Zariski closure of the torsion points on a closed subvariety X is a finite union of torsion translates ζ + H as above) and a positive lower bound for ĥ on the complement in X of the union of all such translates contained in X, which is a finite union. To the extent permitted by Lean 4 (Mathlib), these results are formalized in Lean.

## Lean 4 Formalization

Parts of this paper's argument are formalized in [`lean/`](lean/) (22 statements, zero custom axioms, checked with `lake comparator` using `nanoda 0.4.32` against [`comparator/`](comparator/)). These verify Lemma 2.1(1) for polynomial maps, and Theorem 5.1 and Proposition 5.2 given Northcott's theorem and facts about heights and algebraic groups; for the forward implication of Theorem 1.1, Theorems 3.1 and 4.1 are taken as explicit inputs in Lean (both remain unformalized), and Theorem 1.2 assumes Theorem 1.1 and Φ-torsion density. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact scope and verification instructions.

## Contents (`v2`)

- `paper_102-3U_v2_37fbab3c.pdf` — Complete manuscript (`v2`, 23 pages; MD5 `37fbab3ccb198101440f4d428308a706`).
- `paper_102-3U_v2.tex` — Standalone public LaTeX source (`v2`; MD5 `03c6751d15fa656181de110587d16e1b`).
- `lean/` — Verified Lean 4 formalization companion (`BogomolovDrinfeld`, Apache License 2.0).
- `comparator/` — Independent `lake comparator` challenge harness (Apache License 2.0).
- `SHA256SUMS` — SHA-256 manifest of all repository files.

The initial `v1` release remains preserved at tag [`v1`](https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/tree/v1).

## Rights

- **Manuscript and LaTeX source (`paper_102-3U_v2_37fbab3c.pdf`, `paper_102-3U_v2.tex`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
