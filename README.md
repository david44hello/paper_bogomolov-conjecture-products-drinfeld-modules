# A Bogomolov Theorem for Products of Drinfeld Modules of Arbitrary Ranks

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/TVDIF.BNZUX  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25766982  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25361584  
**Hexagon Math:** https://hexagonmath.org/2612.03663

## Abstract

Let A be the ring of functions on a smooth projective geometrically integral curve over 𝔽_q that are regular away from a fixed closed point ∞, let K be a finite extension of Frac(A), and let Φ = (φ₁, …, φ_g) be a finite product of Drinfeld A-modules over K (of generic characteristic) of arbitrary, possibly unequal, ranks r₁, …, r_g, acting on 𝔾_a^g and equipped with the sum ĥ of the canonical heights of Denis. We prove that an irreducible closed subvariety X ⊂ 𝔾_a^g over K̄ contains a Zariski-dense sequence of points P_n with ĥ(P_n) → 0 if and only if X = ζ + H, where ζ is a torsion point of Φ and H is a reduced connected algebraic subgroup in which the Φ-torsion points are Zariski-dense. This is an analogue of the Bogomolov conjecture for arbitrary finite products of Drinfeld modules; earlier work of Bosser and Scanlon covers powers of a single Drinfeld module and, by isogeny, products of pairwise isogenous ones. For unequal ranks, H need not be a Φ-submodule, as an example of Denis, worked out by Demangos, shows. We characterize these subgroups as follows. For a nonconstant t ∈ A, let S = (φ_{1,t^{c₁}}, …, φ_{g,t^{c_g}}) with c_i = lcm(r₁, …, r_g)/r_i, so that all components of S are additive polynomials of the same degree (the equal-degree action of Bosser). The subgroups H are exactly the reduced connected algebraic subgroups with S(H) = H; this class does not depend on t, and each such H splits as a product along the classes of coordinates whose ranks have the same prime-to-p part, where p is the characteristic of 𝔽_q. When all ranks are equal, they are exactly the reduced connected algebraic Φ-submodules. As consequences, we obtain a Manin–Mumford theorem for arbitrary finite products of Drinfeld modules (the Zariski closure of the torsion points on a closed subvariety X is a finite union of torsion translates ζ + H as above) and a positive lower bound for ĥ on the complement in X of the union of all such translates contained in X, which is a finite union.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). 12 of 22 checked statements are proved unconditionally (Lemma 2.1(1) for the polynomial maps and supporting algebraic steps), and 10 (Theorem 5.1, Proposition 5.2, the forward implication of Theorem 1.1, and Theorem 1.2) are proved conditionally as abstract deductions from explicit hypotheses (Northcott's theorem, Zariski-topology, Noetherianity, and countability facts, facts about heights and algebraic groups, the paper's Siu-derived domination estimate from Section 4.1, Theorems 3.1 and 4.1, Theorem 1.1, and torsion density) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms); their geometric specialization is not formalized. Theorems 1.1, 1.2, 3.1, and 4.1 themselves are not formalized in Lean as stated.

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bogomolov-conjecture-products-drinfeld-modules/

## Contents

- `paper/bogomolov_drinfeld_products_v4.pdf`: the paper (v4, 24 pages).
- `paper/bogomolov_drinfeld_products_v4.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/blob/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:21:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_bogomolov-conjecture-products-drinfeld-modules/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 19:49:04 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982210** (`2026-12-29 20:41:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
