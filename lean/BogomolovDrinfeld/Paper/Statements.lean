-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BogomolovDrinfeld.Defs.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Logic.Function.Conjugate
public import Mathlib.RingTheory.Algebraic.Basic
public import BogomolovDrinfeld.Proofs.BoxCounting
public import BogomolovDrinfeld.Proofs.Deductions
public import BogomolovDrinfeld.Proofs.Exponents
public import BogomolovDrinfeld.Proofs.Heights
public import BogomolovDrinfeld.Proofs.Quotient
public import BogomolovDrinfeld.Proofs.Bridges
public import BogomolovDrinfeld.Proofs.Forward
public import BogomolovDrinfeld.Proofs.Comparison
public import BogomolovDrinfeld.Proofs.Tate

/-!
# Statements

One theorem per formalized claim. Not formalized: Theorems 3.1 and 4.1 and Propositions 2.2, 2.4 and
4.3(1)-(2); Theorem 1.1 (1) ⇒ (3) is proved only from Theorems 3.1 and 4.1 as named inputs. Every fact
used from outside this formalization is an explicit, named hypothesis.
-/

public section

namespace BogomolovDrinfeld

open Filter Topology Set
open scoped ENNReal

/-- Section 1 (the equal-degree exponents): for ranks `r i ≥ 1` and `deg t ≥ 1`, each `d i ≥ 1`,
`c i * d i = D`, `c i ≥ 1`, and the common degree `q ^ D` of the `S i` is at least `2`. -/
theorem setup_equal_degree {g : ℕ} (r : Fin g → ℕ) (degT q : ℕ) (hr : ∀ i, 1 ≤ r i)
    (hdeg : 1 ≤ degT) (hq : 2 ≤ q) (i : Fin g) :
    1 ≤ dExp r degT i ∧ cExp r degT i * dExp r degT i = DExp r degT ∧ 1 ≤ cExp r degT i ∧
      2 ≤ q ^ DExp r degT :=
  setup_equal_degree_proof r degT q hr hdeg hq i

/-- Lemma 2.1(1): the canonical local height `λ = lim_n log⁺_b |f^n(x)|_v / Q^n` of an additive map
at a non-archimedean absolute value is ultrametric, even, and invariant under translation by its
zeros. Application input `hlim`: the limit defining `λ` exists at every point (for the paper's
`S_i`, the convergence of the Tate construction of Section 2.1). -/
theorem lemma_2_1_part1 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v)
    (f : L →+ L) (b Q : ℝ) (hb : 1 < b) (hQ : 0 < Q) (lam : L → ℝ)
    (hlim : ∀ x, Tendsto (fun n => tateApprox v f b Q n x) atTop (𝓝 (lam x))) :
    (∀ x y, lam (x + y) ≤ max (lam x) (lam y)) ∧ (∀ x y, lam (x - y) ≤ max (lam x) (lam y)) ∧
      (∀ x, lam (-x) = lam x) ∧ (∀ ω, lam ω = 0 → ∀ x, lam (x + ω) = lam x) :=
  lemma_2_1_part1_proof v hv f b Q hb hQ lam hlim

/-- Lemma 2.1(2): a height that is a finite nonnegative combination of nonnegative, even,
ultrametric local heights is subadditive, even, and invariant under translation by its zeros. -/
theorem lemma_2_1_part2 {G ι : Type*} [AddCommGroup G] (s : Finset ι) (w : ι → ℝ)
    (lam : ι → G → ℝ) (hw : ∀ v ∈ s, 0 ≤ w v) (hnn : ∀ v ∈ s, ∀ x, 0 ≤ lam v x)
    (hadd : ∀ v ∈ s, ∀ x y, lam v (x + y) ≤ max (lam v x) (lam v y))
    (hneg : ∀ v ∈ s, ∀ x, lam v (-x) = lam v x) :
    (∀ P Q, ∑ v ∈ s, w v * lam v (P + Q) ≤ ∑ v ∈ s, w v * lam v P + ∑ v ∈ s, w v * lam v Q) ∧
      (∀ P Q, ∑ v ∈ s, w v * lam v (P - Q) ≤ ∑ v ∈ s, w v * lam v P + ∑ v ∈ s, w v * lam v Q) ∧
      (∀ P, ∑ v ∈ s, w v * lam v (-P) = ∑ v ∈ s, w v * lam v P) ∧
      (∀ ζ, ∑ v ∈ s, w v * lam v ζ = 0 →
        ∀ P, ∑ v ∈ s, w v * lam v (P + ζ) = ∑ v ∈ s, w v * lam v P) :=
  lemma_2_1_part2_proof s w lam hw hnn hadd hneg

/-- Lemma 2.3: on an irreducible variety `Y` of positive dimension (here: an infinite irreducible
T1 space with countably many closed subsets, as `Y(K̄)` with the Zariski topology for countable `K̄`),
for a nonnegative height `h` the following are equivalent: a dense sequence of points with heights
tending to `0`; vanishing essential minimum; a generic sequence with heights tending to `0`. -/
theorem lemma_2_3 {Y : Type*} [TopologicalSpace Y] [T1Space Y] [IrreducibleSpace Y] [Infinite Y]
    (hcount : {Z : Set Y | IsClosed Z}.Countable) (h : Y → ℝ) (hnn : ∀ P, 0 ≤ h P) :
    List.TFAE
      [∃ P : ℕ → Y, Dense (Set.range P) ∧ Tendsto (fun n => h (P n)) atTop (𝓝 0),
       essMin h = 0,
       ∃ P : ℕ → Y, IsGenericSeq P ∧ Tendsto (fun n => h (P n)) atTop (𝓝 0)] :=
  lemma_2_3_proof hcount h hnn

/-- Step 3.3 (power-mean lower bound): if `M` nonnegative masses sum to at least `1/2` and
`M ≤ B`, then the sum of their `N`-th powers is at least `(1/2)^N / B^(N-1)`. -/
theorem step_3_3_power_mean {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) (a : Fin M → ℝ)
    (ha : ∀ ν, 0 ≤ a ν) (hsum : 1 / 2 ≤ ∑ ν, a ν) (B : ℝ) (hB : (M : ℝ) ≤ B) :
    (1 / 2 : ℝ) ^ N / B ^ (N - 1) ≤ ∑ ν, a ν ^ N :=
  step_3_3_power_mean_proof hM hN a ha hsum B hB

/-- Step 3.4 (weight of the extended basis): if `{1, ..., N-1} × I ⊆ J`, `|I| = m`,
`|J| = N m - d` with `d < m`, and every weight `d i ≥ 1`, then `w(J) ≥ (N-1) w(I) + 1`. -/
theorem step_3_4_weight_bound {N g : ℕ} (hN : 2 ≤ N) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i)
    (I : Finset (Fin g)) (J : Finset (Fin (N - 1) × Fin g))
    (hIJ : (Finset.univ : Finset (Fin (N - 1))) ×ˢ I ⊆ J) (m dd : ℕ) (hIcard : I.card = m)
    (hJcard : J.card = N * m - dd) (hdm : dd < m) :
    (N - 1) * ∑ i ∈ I, d i + 1 ≤ ∑ ji ∈ J, d ji.2 :=
  step_3_4_weight_bound_proof hN d hd I J hIJ m dd hIcard hJcard hdm

/-- Step 3.4 (the contradiction): a lower bound `c q^(-aL)` and an upper bound `C₂ q^(-bL)` with
`b ≥ a + 1` cannot both hold for every `L ≥ 1`. -/
theorem step_3_4_contradiction (c C₂ q : ℝ) (hc : 0 < c) (hC : 0 < C₂) (hq : 1 < q) (a b : ℕ)
    (hab : a + 1 ≤ b)
    (hbound : ∀ L : ℕ, 1 ≤ L → c * (q ^ (a * L))⁻¹ ≤ C₂ * (q ^ (b * L))⁻¹) : False :=
  step_3_4_contradiction_proof c C₂ q hc hC hq a b hab hbound

/-- Lemma 4.2 (vanishing of the mixed heights): if
`∑_{k=0}^{m+1} binom(m+1, k) λ^k x_k = 0` for every rational `λ > 0`, then every `x_k = 0`
(in particular `x_0 = x_1 = 0`). -/
theorem lemma_4_2_coefficients_vanish (m : ℕ) (x : ℕ → ℝ)
    (hvanish : ∀ lam : ℚ, 0 < lam →
      ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * (lam : ℝ) ^ k * x k = 0) :
    ∀ k ≤ m + 1, x k = 0 :=
  lemma_4_2_coefficients_vanish_proof m x hvanish

/-- Step 4.2.1 (Frobenius descent): in characteristic `p`, if
`φ(x) = a x + ∑_{k=1}^n b_k x^(q^k)` and `φ̃(u) = a^(p^e) u + ∑_{k=1}^n b_k^(p^e) u^(q^k)`, then
`φ̃(x^(p^e)) = φ(x)^(p^e)`. -/
theorem step_4_2_1_frobenius_descent {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (q e n : ℕ) (a : K) (b : ℕ → K) (x : K) :
    a ^ p ^ e * x ^ p ^ e + ∑ k ∈ Finset.Icc 1 n, b k ^ p ^ e * (x ^ p ^ e) ^ q ^ k =
      (a * x + ∑ k ∈ Finset.Icc 1 n, b k * x ^ q ^ k) ^ p ^ e :=
  step_4_2_1_frobenius_descent_proof p q e n a b x

/-- Proposition 4.3(3), from part (1): if `c_i r_i deg t = D` and
`r₁ p^(e - e₁) = r₂ p^(e - e₂)` with `e = max e₁ e₂`, then `m₀ := c₁ p^e₁ = c₂ p^e₂`, `p^e ∣ m₀`,
and `a_* := t^(m₀ / p^e)` satisfies `a_*^(p^(e - e₁)) = t^c₁` and `a_*^(p^(e - e₂)) = t^c₂`. -/
theorem prop_4_3_part3_exponents (p r₁ r₂ degT D c₁ c₂ e₁ e₂ : ℕ) (hp : 1 ≤ p) (hr₁ : 1 ≤ r₁)
    (hdeg : 1 ≤ degT) (hc₁ : c₁ * (r₁ * degT) = D) (hc₂ : c₂ * (r₂ * degT) = D)
    (hrank : r₁ * p ^ (max e₁ e₂ - e₁) = r₂ * p ^ (max e₁ e₂ - e₂)) {R : Type*} [Monoid R]
    (t : R) :
    c₁ * p ^ e₁ = c₂ * p ^ e₂ ∧ p ^ max e₁ e₂ ∣ c₁ * p ^ e₁ ∧
      (t ^ (c₁ * p ^ e₁ / p ^ max e₁ e₂)) ^ p ^ (max e₁ e₂ - e₁) = t ^ c₁ ∧
      (t ^ (c₁ * p ^ e₁ / p ^ max e₁ e₂)) ^ p ^ (max e₁ e₂ - e₂) = t ^ c₂ :=
  prop_4_3_part3_exponents_proof p r₁ r₂ degT D c₁ c₂ e₁ e₂ hp hr₁ hdeg hc₁ hc₂ hrank t

/-- Proposition 1.3(2) (rank classes): `r i / r j ∈ p ^ ℤ` is an equivalence relation, and the
rank identity `r_i p^(e - e₁) = r_j p^(e - e₂)` of Proposition 4.3(1) puts `i` and `j` in the
same class. -/
theorem prop_1_3_part2_rank_classes {g : ℕ} (p : ℕ) (r : Fin g → ℕ) :
    Equivalence (rankRel p r) ∧
      ∀ i j : Fin g, ∀ e₁ e₂ : ℕ,
        r i * p ^ (max e₁ e₂ - e₁) = r j * p ^ (max e₁ e₂ - e₂) → rankRel p r i j :=
  prop_1_3_part2_rank_classes_proof p r

/-- Proposition 1.3(3) (equal ranks, arithmetic part): if all ranks equal `r₀ ≥ 1`, then every
`c i = 1` (so `S = Φ_t`), and `r₀ p^(e - e₁) = r₀ p^(e - e₂)` forces `e₁ = e₂`. -/
theorem prop_1_3_part3_equal_ranks {g : ℕ} (r : Fin g → ℕ) (degT p r₀ : ℕ) (hr₀ : 1 ≤ r₀)
    (hr : ∀ i, r i = r₀) (hdeg : 1 ≤ degT) (hp : 2 ≤ p) :
    (∀ i, cExp r degT i = 1) ∧
      ∀ e₁ e₂ : ℕ, r₀ * p ^ (max e₁ e₂ - e₁) = r₀ * p ^ (max e₁ e₂ - e₂) → e₁ = e₂ :=
  prop_1_3_part3_equal_ranks_proof r degT p r₀ hr₀ hr hdeg hp

/-- Proposition 5.2 (density of torsion in a connected `S`-stable subgroup `H`). `G` is the group
`H(K̄)` with the Zariski topology (translations continuous), `S` is `S|_H`, `T = H(K̄) ∩ Φ[tors]`,
`h` is the canonical height, `ρ : G → W` is the quotient by the identity component `Z°` of the
closure `Z` of `T`, and `F` is the endomorphism of `W` induced by `S`. Application inputs: `comm`
(`ρ ∘ S = F ∘ ρ`); `proj` (`ρ` is onto); `surj` (`S|_H` is onto); `onto`, `ontoDiff` (`S` and each
`S^k - id`, `k ≥ 1`, map `Z°` onto `Z°`: finite kernel on a connected group); `components` (`ρ(T)`
lies in the finite group `Z/Z°`); `kerSub` (`Z° ⊆ Z`); `hq`, `scale`, `nonneg`, `heightZero`
(`h(S z) = q^D h(z)` with `q^D > 1`, `h ≥ 0`, and `h` vanishes only on torsion); `comparison`
(`h_Weil(ρ z) ≤ D h(z) + C`: the Weil height inequality for `ρ` with Lemma 2.1(3)); `rationalInverse`
(if `F` is injective, every point of `W` lies in a set of points rational over a finite extension
that is closed under `F⁻¹` and has Northcott's property). Conclusion: `T` is dense in `G`. -/
theorem prop_5_2 {G W : Type*} [AddCommGroup G] [AddCommGroup W] [TopologicalSpace G]
    (S : G →+ G) (F : W →+ W) (ρ : G →+ W) (h : G → ℝ) (q : ℝ) (T : AddSubgroup G)
    (w : W → ℝ) (D C : ℝ) (trans : ∀ z : G, Continuous fun u => z + u)
    (comm : Function.Semiconj ρ S F) (proj : Function.Surjective ρ)
    (surj : Function.Surjective S) (onto : Set.SurjOn S (ρ.ker : Set G) (ρ.ker : Set G))
    (ontoDiff : ∀ k : ℕ, 0 < k →
      Set.SurjOn (fun y => (⇑S)^[k] y - y) (ρ.ker : Set G) (ρ.ker : Set G))
    (components : (ρ '' (T : Set G)).Finite)
    (kerSub : (ρ.ker : Set G) ⊆ closure (T : Set G))
    (hq : 1 < q) (scale : ∀ z, h (S z) = q * h z) (nonneg : ∀ z, 0 ≤ h z)
    (heightZero : ∀ z, h z = 0 → z ∈ T) (hD : 0 ≤ D) (comparison : ∀ z, w (ρ z) ≤ D * h z + C)
    (rationalInverse : Function.Injective F → ∀ v : W, ∃ K : Set W, v ∈ K ∧
      (∀ z, F z ∈ K → z ∈ K) ∧ (∀ B : ℝ, {z ∈ K | w z ≤ B}.Finite)) :
    Dense (T : Set G) :=
  prop_5_2_proof S F ρ h q T w D C trans comm proj surj onto ontoDiff components kerSub hq scale nonneg heightZero hD comparison rationalInverse

/-- Theorem 1.2, deduced from Theorem 1.1 and Proposition 5.2. `Y` is `G(K̄)` with the Zariski
topology (Noetherian, T1, countable); `h ≥ 0` vanishes exactly on `T = Φ[tors]`; `Special W` means
`W` is a torsion translate of a connected `S`-stable subgroup, and positive-dimensional means
`W.Nontrivial`. Hypotheses: `thm11` (Theorem 1.1, (1) ⇔ (3), for irreducible closed `Z`) and
`prop52` (special sets are irreducible, closed, with dense torsion: Proposition 5.2). Conclusions,
for a closed `X`: (1) the closure of `X ∩ T` is a finite union of special subsets of `X`; (2) the
unions `X*` of all special subsets of `X` and `X°` of the positive-dimensional ones are finite unions,
hence closed; some `ε > 0` bounds `h` below on `X \ X*`; and the points of `X \ X°` of height
below `ε` are finitely many torsion points. -/
theorem theorem_1_2 {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.NoetherianSpace Y]
    [T1Space Y] [Countable Y] (h : Y → ℝ) (hnn : ∀ P, 0 ≤ h P) (T : Set Y)
    (hT : ∀ P, P ∈ T ↔ h P = 0) (Special : Set Y → Prop)
    (thm11 : ∀ Z : Set Y, IsClosed Z → IsIrreducible Z →
      ((∃ P : ℕ → Y, (∀ n, P n ∈ Z) ∧ Z ⊆ closure (Set.range P) ∧
        Tendsto (fun n => h (P n)) atTop (𝓝 0)) ↔ Special Z))
    (prop52 : ∀ W, Special W → IsClosed W ∧ IsIrreducible W ∧ W ⊆ closure (W ∩ T))
    (X : Set Y) (hX : IsClosed X) :
    (∃ s : Finset (Set Y), (∀ W ∈ s, Special W ∧ W ⊆ X) ∧ closure (X ∩ T) = ⋃ W ∈ s, W) ∧
    (∃ s : Finset (Set Y), (∀ W ∈ s, Special W ∧ W ⊆ X) ∧
      ⋃₀ {W | Special W ∧ W ⊆ X} = ⋃ W ∈ s, W) ∧
    IsClosed (⋃₀ {W | Special W ∧ W ⊆ X}) ∧
    (∃ s : Finset (Set Y), (∀ W ∈ s, Special W ∧ W ⊆ X ∧ W.Nontrivial) ∧
      ⋃₀ {W | Special W ∧ W ⊆ X ∧ W.Nontrivial} = ⋃ W ∈ s, W) ∧
    IsClosed (⋃₀ {W | Special W ∧ W ⊆ X ∧ W.Nontrivial}) ∧
    ∃ ε > 0, (∀ P ∈ X \ ⋃₀ {W | Special W ∧ W ⊆ X}, ε ≤ h P) ∧
      {P ∈ X \ ⋃₀ {W | Special W ∧ W ⊆ X ∧ W.Nontrivial} | h P < ε}.Finite ∧
      {P ∈ X \ ⋃₀ {W | Special W ∧ W ⊆ X ∧ W.Nontrivial} | h P < ε} ⊆ T :=
  theorem_1_2_proof h hnn T hT Special thm11 prop52 X hX

/-- Theorem 1.1, direction (3) ⇒ (1), with Proposition 5.2 proved in place: statement (1) of Theorem 1.1
for every torsion translate, from application inputs alone. `Y = G(K̄)` with the Zariski topology
(countable, translations continuous), `T = Φ[tors]` is the zero set of the canonical height `h ≥ 0`
(`hT`), `H` is a connected `S`-stable subgroup with the subspace topology, `S` is `S|_H`, and
`ρ : H → W` is the quotient by the identity component of the closure of `H ∩ T`. The inputs on `S`,
`F`, `ρ` and `rationalInverse` are those of `prop_5_2`; its height comparison is replaced by `bound`
(`|h_Weil - h| ≤ C_S`, Lemma 2.1(3)) and `poly` (the Weil height inequality for `ρ`, slope `D ≥ 0`).
Then every torsion translate `ζ + H` contains a dense sequence of points whose heights tend to `0`. -/
theorem theorem_1_1_three_imp_one_of_inputs {Y W : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [Countable Y] [AddCommGroup W] (trans : ∀ z : Y, Continuous fun u => z + u)
    (H T : AddSubgroup Y) (h : Y → ℝ) (hT : ∀ x, x ∈ T ↔ h x = 0)
    (S : H →+ H) (F : W →+ W) (ρ : H →+ W) (q : ℝ) (w : W → ℝ) (D Cρ CS : ℝ)
    (comm : Function.Semiconj ρ S F) (proj : Function.Surjective ρ) (surj : Function.Surjective S)
    (onto : Set.SurjOn S (ρ.ker : Set H) (ρ.ker : Set H))
    (ontoDiff : ∀ k : ℕ, 0 < k → Set.SurjOn (fun y => (⇑S)^[k] y - y) (ρ.ker : Set H) (ρ.ker : Set H))
    (components : (ρ '' (T.comap H.subtype : Set H)).Finite)
    (kerSub : (ρ.ker : Set H) ⊆ closure (T.comap H.subtype : Set H))
    (hq : 1 < q) (scale : ∀ z : H, h (S z) = q * h z) (nonneg : ∀ z, 0 ≤ h z)
    (hD : 0 ≤ D) (hWeil : H → ℝ) (bound : ∀ z : H, |hWeil z - h z| ≤ CS)
    (poly : ∀ z : H, w (ρ z) ≤ D * hWeil z + Cρ)
    (rationalInverse : Function.Injective F → ∀ v : W, ∃ K : Set W, v ∈ K ∧
      (∀ z, F z ∈ K → z ∈ K) ∧ (∀ B : ℝ, {z ∈ K | w z ≤ B}.Finite))
    (ζ : Y) (hζ : ζ ∈ T) :
    ∃ P : ℕ → Y, (∀ n, P n ∈ (fun x => ζ + x) '' (H : Set Y)) ∧
      (fun x => ζ + x) '' (H : Set Y) ⊆ closure (Set.range P) ∧
      Tendsto (fun n => h (P n)) atTop (𝓝 0) :=
  theorem_1_1_three_imp_one_of_inputs_proof trans H T h hT S F ρ q w D Cρ CS comm proj surj onto ontoDiff components kerSub hq scale nonneg hD hWeil bound poly rationalInverse ζ hζ

/-- Theorem 5.1 (torsion translate). `G = M ^ g` carries the product `Φ = (φ 1, ..., φ g)` and
`S = Sendo φ t c`; `H` is an `S`-stable subgroup. Application inputs: `ht` (`t` is nonzero and not a
root of unity; see `powers_injective`); `hsurj` (each `(S^a - S^b)|_H`, `a > b`, is surjective: the
paper's step from its finite kernel and the connectedness of `H`); `hNorth` (Northcott on the set
`Krat` of `K`-rational points of `G/H` for the Weil height `hW`); `hKrat` (the orbit of `ρ(x₀)` is
`K`-rational); and the height estimate through its three ingredients:
`scale` (`ĥ(S z) = Q ĥ(z)`, Denis's functional equation with `Q = q^D`), `bound`
(`|h_Weil(z) - ĥ(z)| ≤ C_S`, Lemma 2.1(3)), and `poly` (`h_W(ρ z) ≤ D_ρ h_Weil(z) + C_ρ` with
`D_ρ ≥ 0`, the Weil height inequality for the polynomial quotient map `ρ`). If `x₀ + H` contains
points `P n` with `ĥ(P n) → 0`, then `x₀ ∈ Φ[tors] + H`. -/
theorem theorem_5_1_of_inputs {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] {g : ℕ}
    (φ : Fin g → A →+* AddMonoid.End M) (t : A) (c : Fin g → ℕ) (hc : ∀ i, 1 ≤ c i)
    (ht : ∀ m n : ℕ, t ^ m = t ^ n → m = n)
    (H : AddSubgroup (Fin g → M)) (hSH : ∀ x ∈ H, Sendo φ t c x ∈ H)
    (hsurj : ∀ a b : ℕ, b < a → ∀ y ∈ H,
      ∃ x ∈ H, (⇑(Sendo φ t c))^[a] x - (⇑(Sendo φ t c))^[b] x = y)
    (hhat : (Fin g → M) → ℝ) (Q : ℝ) (hW : (Fin g → M) ⧸ H → ℝ)
    (Krat : Set ((Fin g → M) ⧸ H)) (hNorth : ∀ B : ℝ, {y ∈ Krat | hW y ≤ B}.Finite)
    (hWeil : (Fin g → M) → ℝ) (Dρ Cρ CS : ℝ) (hD : 0 ≤ Dρ)
    (scale : ∀ z, hhat (Sendo φ t c z) = Q * hhat z)
    (bound : ∀ z, |hWeil z - hhat z| ≤ CS)
    (poly : ∀ z, hW (QuotientAddGroup.mk z) ≤ Dρ * hWeil z + Cρ)
    (x₀ : Fin g → M)
    (hKrat : ∀ k : ℕ,
      (QuotientAddGroup.mk ((⇑(Sendo φ t c))^[k] x₀) : (Fin g → M) ⧸ H) ∈ Krat)
    (P : ℕ → Fin g → M) (hP : ∀ n, P n - x₀ ∈ H)
    (hPlim : Tendsto (fun n => hhat (P n)) atTop (𝓝 0)) :
    ∃ ζ ∈ prodTors φ, ∃ h ∈ H, x₀ = ζ + h :=
  theorem_5_1_of_inputs_proof φ t c hc ht H hSH hsurj hhat Q hW Krat hNorth hWeil Dρ Cρ CS hD scale bound poly x₀ hKrat P hP hPlim

/-- Lemma 4.2, final step. `H` is the irreducible group `H(K̄)` with the Zariski topology
(translations continuous), `T = π_I⁻¹(Φ_I[tors])` is a dense subgroup, `h = ĥ_S ≥ 0` is subadditive
(Lemma 2.1(2)) and splits as `h = L + M` with `L = h_{L₂}` vanishing on `T`. Application input
`domination`: for every rational `η > 0` there is a proper closed `Z_η` off which
`M ≤ L / ε + 2η / ε` (the estimate the paper derives from Siu's inequality). Conclusion: `h`
vanishes on `T`, i.e. `π_I⁻¹(Φ_I[tors]) ⊆ Φ[tors]` once `ĥ = 0` is identified with torsion. -/
theorem lemma_4_2_final_step {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IrreducibleSpace H] (trans : ∀ P : H, Continuous fun Q => P + Q)
    (T : AddSubgroup H) (dense : Dense (T : Set H)) (h L M : H → ℝ)
    (nonneg : ∀ P, 0 ≤ h P) (sub : ∀ P Q, h (P - Q) ≤ h P + h Q)
    (splitHeight : ∀ P, h P = L P + M P) (zero : ∀ P ∈ T, L P = 0)
    (ε : ℝ) (hε : 0 < ε)
    (domination : ∀ η : ℚ, 0 < η → ∃ Z : Set H, IsClosed Z ∧ Z ≠ univ ∧
      ∀ P ∉ Z, M P ≤ 1 / ε * L P + 2 * (η : ℝ) / ε) :
    ∀ P ∈ T, h P = 0 :=
  lemma_4_2_final_step_proof trans T dense h L M nonneg sub splitHeight zero ε hε domination

/-- Theorem 1.1, proof of (1) ⇒ (3), the passage from `X = x₀ + H` to small points of `H`: in a
T1 group with countably many closed sets and continuous translations, if the closed irreducible
coset `X = x₀ + H` contains a dense sequence `u` with `h(u n) → 0` for a nonnegative subadditive
height `h`, then there are `v n ∈ X` with `v n - u n ∈ H`, `h(v n) + h(u n) → 0`,
`h(v n - u n) → 0`, and the differences `v n - u n` generic in `H` (each proper closed subset of
`H` contains finitely many of them). Genericity of the pairs in `X²` is not claimed. -/
theorem theorem_1_1_small_differences {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [T1Space Y] (hcount : {Z : Set Y | IsClosed Z}.Countable)
    (trans : ∀ z : Y, Continuous fun u => z + u)
    (H : AddSubgroup Y) (x₀ : Y) (h : Y → ℝ) (nonneg : ∀ z, 0 ≤ h z)
    (sub : ∀ x y, h (x - y) ≤ h x + h y)
    (X : Set Y) (hX : X = (fun x => x₀ + x) '' (H : Set Y))
    (hcl : IsClosed X) (hir : IsIrreducible X)
    (u : ℕ → Y) (hu : ∀ n, u n ∈ X) (hd : X ⊆ closure (Set.range u))
    (ht : Tendsto (fun n => h (u n)) atTop (𝓝 0)) :
    ∃ v : ℕ → Y, (∀ n, v n ∈ X) ∧ (∀ n, v n - u n ∈ H) ∧
      Tendsto (fun n => h (v n) + h (u n)) atTop (𝓝 0) ∧
      Tendsto (fun n => h (v n - u n)) atTop (𝓝 0) ∧
      ∀ Z : Set Y, IsClosed Z → Z ⊂ (H : Set Y) → {n | v n - u n ∈ Z}.Finite :=
  theorem_1_1_small_differences_proof hcount trans H x₀ h nonneg sub X hX hcl hir u hu hd ht

/-- Theorem 1.1, direction (1) ⇒ (3), as a conditional composition. `G = M ^ g` carries any topology
(the Zariski topology on `G(K̄)`: T1, countably many closed sets, continuous translations), the product
`Φ`, `S = Sendo φ t c`, and the canonical height `h ≥ 0`, which vanishes only on `Φ[tors]`, is
subadditive (Lemma 2.1(2)), satisfies `h(S z) = Q h(z)` and is within `B` of the Weil height
(Lemma 2.1(3)). Inputs `thm31` and `thm41` are the paper's Theorems 3.1 and 4.1 (not formalized);
`quotients` packages, for each closed irreducible `S`-stable subgroup, the surjectivity of
`S^a - S^b` and the quotient Weil height, its inequality and Northcott on the rational orbit (the
inputs of Theorem 5.1). If the closed irreducible `X` contains a dense sequence with heights tending
to `0`, then `X = ζ + H` with `ζ ∈ Φ[tors]` and `H` a closed irreducible `S`-stable subgroup. -/
theorem theorem_1_1_one_imp_three {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M]
    {g : ℕ} [TopologicalSpace (Fin g → M)] [T1Space (Fin g → M)]
    (hcount : {Z : Set (Fin g → M) | IsClosed Z}.Countable)
    (trans : ∀ z : Fin g → M, Continuous fun u => z + u)
    (φ : Fin g → A →+* AddMonoid.End M) (t : A) (c : Fin g → ℕ) (hc : ∀ i, 1 ≤ c i)
    (ht : ∀ m n : ℕ, t ^ m = t ^ n → m = n)
    (h hWeil : (Fin g → M) → ℝ) (Q B : ℝ)
    (nonneg : ∀ z, 0 ≤ h z) (zero : ∀ z, h z = 0 → z ∈ prodTors φ)
    (sub : ∀ x y, h (x - y) ≤ h x + h y)
    (scale : ∀ z, h (Sendo φ t c z) = Q * h z)
    (bound : ∀ z, |hWeil z - h z| ≤ B)
    (X : Set (Fin g → M)) (hcl : IsClosed X) (hir : IsIrreducible X)
    (thm31 : X.Nontrivial →
      (∃ u : ℕ → Fin g → M, (∀ n, u n ∈ X) ∧ Tendsto (fun n => h (u n)) atTop (𝓝 0) ∧
        ∀ Z, IsClosed Z → Z ⊂ X → ∀ᶠ n in atTop, u n ∉ Z) →
      ∃ x₀ : Fin g → M, ∃ H : AddSubgroup (Fin g → M), X = (fun x => x₀ + x) '' (H : Set (Fin g → M)))
    (thm41 : ∀ H : AddSubgroup (Fin g → M), IsClosed (H : Set (Fin g → M)) → IsIrreducible (H : Set (Fin g → M)) →
      (H : Set (Fin g → M)).Nontrivial →
      (∃ u : ℕ → Fin g → M, (∀ n, u n ∈ H) ∧ Tendsto (fun n => h (u n)) atTop (𝓝 0) ∧
        ∀ Z, IsClosed Z → Z ⊂ (H : Set (Fin g → M)) → ∀ᶠ n in atTop, u n ∉ Z) →
      (Sendo φ t c) '' (H : Set (Fin g → M)) = (H : Set (Fin g → M)))
    (quotients : ∀ H : AddSubgroup (Fin g → M), IsClosed (H : Set (Fin g → M)) → IsIrreducible (H : Set (Fin g → M)) →
      (Sendo φ t c) '' (H : Set (Fin g → M)) = (H : Set (Fin g → M)) →
      (∀ a b : ℕ, b < a → ∀ y ∈ H, ∃ x ∈ H, (⇑(Sendo φ t c))^[a] x - (⇑(Sendo φ t c))^[b] x = y) ∧
      ∀ x₀ : Fin g → M, ∃ (w : (Fin g → M) ⧸ H → ℝ) (K : Set ((Fin g → M) ⧸ H)) (D C : ℝ),
        0 ≤ D ∧ (∀ z, w (QuotientAddGroup.mk z) ≤ D * hWeil z + C) ∧
        (∀ b : ℝ, {z ∈ K | w z ≤ b}.Finite) ∧
        ∀ k : ℕ, (QuotientAddGroup.mk ((⇑(Sendo φ t c))^[k] x₀) : (Fin g → M) ⧸ H) ∈ K)
    (P : ℕ → Fin g → M) (hP : ∀ n, P n ∈ X) (hd : X ⊆ closure (Set.range P))
    (hPlim : Tendsto (fun n => h (P n)) atTop (𝓝 0)) :
    ∃ ζ ∈ prodTors φ, ∃ H : AddSubgroup (Fin g → M), IsClosed (H : Set (Fin g → M)) ∧
      IsIrreducible (H : Set (Fin g → M)) ∧ (Sendo φ t c) '' (H : Set (Fin g → M)) = (H : Set (Fin g → M)) ∧
      X = (fun x => ζ + x) '' (H : Set (Fin g → M)) :=
  theorem_1_1_one_imp_three_proof hcount trans φ t c hc ht h hWeil Q B nonneg zero sub scale bound X hcl hir thm31 thm41 quotients P hP hd hPlim

/-- Lemma 2.1(1) for the paper's polynomial endomorphisms, with the Tate limit proved: for an
additive `f(x) = a x + ∑_{k=1}^{D} c_k x^(q^k)` with `c_D ≠ 0`, `q ≥ 2`, `D ≥ 1`, at a
non-archimedean absolute value, the limit `λ` of the Tate approximants (with `Q = q^D`) exists at
every point, stays within a constant `C` of `log⁺_b |x|_v`, and is ultrametric, even, and invariant
under translation by its zeros. This removes the input `hlim` of `lemma_2_1_part1` for each `S_i`. -/
theorem tate_limit_polynomial {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (hv : IsNonarchimedean v) (f : L →+ L) (b : ℝ) (hb : 1 < b)
    (q D : ℕ) (hq : 2 ≤ q) (hD : 1 ≤ D) (a : L) (c : ℕ → L) (hlead : c D ≠ 0)
    (hf : ∀ x, f x = a * x + ∑ k ∈ Finset.Icc 1 D, c k * x ^ (q ^ k)) :
    ∃ (lam : L → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ x, Tendsto (fun n => tateApprox v f b ((q ^ D : ℕ) : ℝ) n x) atTop (𝓝 (lam x))) ∧
      (∀ x, |logPlus b (v x) - lam x| ≤ C) ∧
      (∀ x y, lam (x + y) ≤ max (lam x) (lam y)) ∧
      (∀ x y, lam (x - y) ≤ max (lam x) (lam y)) ∧
      (∀ x, lam (-x) = lam x) ∧ (∀ ω, lam ω = 0 → ∀ x, lam (x + ω) = lam x) :=
  tate_limit_polynomial_proof v hv f b hb q D hq hD a c hlead hf

/-- The input `ht` of `theorem_5_1_of_inputs` (`t^m = t^n` only for `m = n`) for an element `t`
transcendental over a field `F`; a nonconstant `t ∈ A` is transcendental over the constant field
`𝔽_q` of `A`. -/
theorem powers_injective {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (t : A) (ht : Transcendental F t) : ∀ m n : ℕ, t ^ m = t ^ n → m = n :=
  powers_injective_proof t ht

/-- Lemma 2.1(3), summation step: if heights are normalized weighted sums of local terms over the
places above finitely many base places, and the local Weil and canonical terms differ by at most
`B v ≥ 0` at a place above `v`, with `B v = 0` outside a finite set `bad` of base places (the good
places, where the canonical metric equals the standard one), then the two heights differ by at
most `∑_{v ∈ bad} B v`, a bound independent of the point. -/
theorem lemma_2_1_height_comparison {V : Type*} (bad : Finset V) (B : V → ℝ)
    (hb : ∀ v, 0 ≤ B v) (good : ∀ v ∉ bad, B v = 0)
    {W : V → Type*} (support : Finset V) (places : ∀ v, Finset (W v))
    (weight localWeil localCanonical : ∀ v, W v → ℝ)
    (nonneg : ∀ v ∈ support, ∀ w ∈ places v, 0 ≤ weight v w)
    (normalized : ∀ v ∈ support, ∑ w ∈ places v, weight v w = 1)
    (bound : ∀ v ∈ support, ∀ w ∈ places v, |localWeil v w - localCanonical v w| ≤ B v) :
    |(∑ v ∈ support, ∑ w ∈ places v, weight v w * localWeil v w) -
      (∑ v ∈ support, ∑ w ∈ places v, weight v w * localCanonical v w)| ≤
        ∑ v ∈ bad, B v :=
  lemma_2_1_height_comparison_proof bad B hb good support places weight localWeil localCanonical nonneg normalized bound

end BogomolovDrinfeld
