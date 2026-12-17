# What to read

This folder formalizes in Lean 4, with Lean's mathematical library Mathlib, the deductions of the paper *A Bogomolov Theorem for Products of Drinfeld Modules of Arbitrary Ranks* that live in algebra, topology and real analysis. The paper's main theorem rests on non-archimedean analytic geometry and arithmetic intersection theory that Lean's library does not contain, so the main theorem is **not** formalized here; what is proved is listed below, each result with the facts it takes as given. Every theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`; every fact taken as given enters as an explicit, named hypothesis of the theorem that uses it. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every numbered claim of the paper to its theorem, or says why it is not formalized; its line numbers refer to the LaTeX source of the paper.

## The setting in Lean

The points `G(K̄) = K̄^g` are modelled as `Fin g → M` for an additive group `M`, the Drinfeld modules as ring homomorphisms `φ i : A →+* AddMonoid.End M`, the torsion `Φ[tors]` and the equal-degree endomorphism `S = (φ 1 (t^c 1), …, φ g (t^c g))` as in `Defs/Basic.lean`. Where the Zariski topology on `G(K̄)` enters, it is an arbitrary topology with the properties the proof uses (T1, Noetherian, countably many closed sets, continuous translations); heights are real-valued functions with the properties the proof uses. These properties are hypotheses, not definitions: the geometric varieties, the global height construction and the Drinfeld modules themselves are not formalized (the local Tate approximants are defined in `Defs/Basic.lean`, and their convergence for the paper's endomorphisms is proved in `Proofs/Tate.lean`).

## What is proved

With no hypothesis beyond the statement:

- The exponents of Section 1: `d_i = r_i deg t ≥ 1`, `c_i d_i = D`, `c_i ≥ 1` and `q^D ≥ 2` (`setup_equal_degree`).
- Lemma 2.1(1) for the paper's endomorphisms: for an additive polynomial `a x + ∑_{k=1}^{D} c_k x^{q^k}` with `c_D ≠ 0` at a non-archimedean absolute value, the Tate limit defining the canonical local height exists, stays within a constant of `log⁺|x|_v`, and is ultrametric, even and invariant under translation by its zeros (`tate_limit_polynomial`).
- Lemma 2.1(2), the finite weighted-sum step: a finite nonnegative combination of nonnegative, even, ultrametric local heights is subadditive, even and invariant under translation by its zeros (`lemma_2_1_part2`).
- The counting steps of Theorem 3.1: the power-mean lower bound of Step 3.3 (`step_3_3_power_mean`), the weight bound `w(J) ≥ (N−1) w(I) + 1` of Step 3.4 (`step_3_4_weight_bound`) and the final contradiction as `L → ∞` (`step_3_4_contradiction`).
- Lemma 4.2, polynomial step: a polynomial in `λ` vanishing on `ℚ_{>0}` has zero coefficients (`lemma_4_2_coefficients_vanish`).
- Step 4.2.1, the Frobenius descent identity `φ̃(x^{p^e}) = φ(x)^{p^e}` in characteristic `p` (`step_4_2_1_frobenius_descent`).
- The exponent computation of Proposition 4.3(3), from the rank identity of 4.3(1): `m_0 = c_1 p^{e_1} = c_2 p^{e_2}`, `p^e ∣ m_0`, and `a_* = t^{m_0/p^e}` (`prop_4_3_part3_exponents`).
- The arithmetic of Proposition 1.3: the rank classes `r_i / r_j ∈ p^ℤ` form an equivalence relation containing the pairs of Proposition 4.3(1) (`prop_1_3_part2_rank_classes`); equal ranks give `c_i = 1` and `e_1 = e_2` (`prop_1_3_part3_equal_ranks`).
- In the proof of Theorem 5.1: for `t` transcendental over the constant field, `t^m = t^n` only when `m = n` (`powers_injective`).

Given facts outside the formalization:

- Lemma 2.1(1) for any additive map, given that the limit defining the canonical local height exists (`lemma_2_1_part1`); `tate_limit_polynomial` proves the limit for the paper's polynomial endomorphisms but is not composed with the other rows.
- Lemma 2.1(3), the summation step: the Weil and canonical heights differ by at most a fixed constant, given local bounds that vanish at the good places, where the canonical metric equals the standard one (`lemma_2_1_height_comparison`; the local bound at each place is part of `tate_limit_polynomial`).
- Lemma 2.3, given the topological facts above (`lemma_2_3`).
- Theorem 5.1, given Northcott's theorem over a global function field on the rational points of `G/H`, the surjectivity of `S^a − S^b` on the connected subgroup `H`, Denis's functional equation `ĥ(S z) = q^D ĥ(z)`, Lemma 2.1(3) and the Weil height inequality for the quotient map (`theorem_5_1_of_inputs`).
- Proposition 5.2, in an abstract form on the group `H(K̄)`, given the algebraic-group facts the proof uses (the quotient by the identity component `Z°` of the closure of the torsion, finitely many components, `S` and `S^k − id` onto `Z°`), the height facts above, and Northcott's property on a set of rational points closed under the inverse of the induced map once that map is injective (`prop_5_2`).
- Theorem 1.1, direction (3) ⇒ (1), given the inputs of Proposition 5.2, Lemma 2.1(3), the Weil height inequality, and countability and continuous translations for the Zariski topology (`theorem_1_1_three_imp_one_of_inputs`).
- The final step of Lemma 4.2, given the domination estimate that the paper derives from Siu's inequality (`lemma_4_2_final_step`).
- The passage in the proof of Theorem 1.1 from small points of `X = x_0 + H` to generic small points of `H`, given the topological facts above and the subadditivity of the height (Lemma 2.1(2)) (`theorem_1_1_small_differences`).

Given results of the paper itself that are not formalized:

- Theorem 1.1, direction (1) ⇒ (3), given Theorems 3.1 and 4.1, together with the topological facts, the height facts (Lemma 2.1(2)–(3), Denis's functional equation, `ĥ = 0` only on torsion) and the inputs of Theorem 5.1 (`theorem_1_1_one_imp_three`). With Lemma 2.3 and the direction (3) ⇒ (1), this reduces Theorem 1.1 in Lean to Theorems 3.1 and 4.1.
- Theorem 1.2, given Theorem 1.1 and, for the torsion translates of `S`-stable subgroups, closedness, irreducibility and density of torsion (Proposition 5.2) (`theorem_1_2`).

## Not formalized

Theorem 3.1, Theorem 4.1, Propositions 2.2 and 2.4, Proposition 4.3(1)–(2), and the geometric specialization of the inputs above. Their proofs use the Berkovich analytification over `ℂ_v`, the canonical semipositive adelic metric and its Chambert-Loir measures, equidistribution of small points over a function field, Siu's inequality on models over a curve, and the Drinfeld exponential, logarithm and uniformization, none of which are formalized here. Hence Theorem 1.1, Theorem 1.2 and Proposition 1.3 are not formalized as wholes.

## Where the Lean proofs differ from the printed ones

- Proposition 5.2: instead of the degree count `deg(Ŝ)^n = #ker(Ŝ^n)`, the induced map permutes the finite union of its iterated kernels, so it is injective; a point of a finite orbit has height zero because the height scales by `q^D > 1`.
- Theorem 1.2: one Noetherian induction gives the finite cover by torsion translates and the height gap together.
- The passage to generic small points of `H` uses fixed small translates instead of the difference map on `X²`; genericity of the pairs in `X²` is not claimed.

## How the release was checked

`scripts/check.sh` (see [README.md](README.md)) builds every proof, checks the hashes of the frozen statement files, scans the sources and compares the axioms Lean reports for every theorem in `CLAIM_MAP.tsv` with [AUDIT.md](AUDIT.md).

With Lean 4.35.0, the clean build and axiom audit passed for all 22 declarations. Lean’s `leanchecker` replayed the 13 modules containing declarations. The root module contains only imports. The full export covered 128 requested names and 21,146 declaration records including dependencies. All seven checker runs accepted the export. These were `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche` and `con-ron` in verified mode, and NanoDa 0.4.19 and 0.4.32. Both NanoDa runs reported zero type-checking errors and a separate error displaying axioms. We checked the axioms directly with Lean and the export inventory.

Both standard and `--paranoid` runs of `lake comparator` (folder [../comparator](../comparator)) accepted all 22 statements using NanoDa 0.4.32 as described in the comparator README. The paranoid run reused the same hash-checked statement and solution exports. The comparison checks agreement with the Lean statements. The claim map explains which paper results and hypotheses those statements represent.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
