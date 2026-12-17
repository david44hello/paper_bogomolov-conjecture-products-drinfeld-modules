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

/-!
# Comparator Challenge Statements

One theorem per formalized claim. Not formalized: Theorems 3.1 and 4.1 and Propositions 2.2, 2.4 and
4.3(1)-(2); Theorem 1.1 (1) ⇒ (3) is proved only from Theorems 3.1 and 4.1 as named inputs. Every fact
used from outside this formalization is an explicit, named hypothesis.
-/

public section

namespace BogomolovDrinfeld

open Filter Topology Set
open scoped ENNReal

theorem setup_equal_degree {g : ℕ} (r : Fin g → ℕ) (degT q : ℕ) (hr : ∀ i, 1 ≤ r i)
    (hdeg : 1 ≤ degT) (hq : 2 ≤ q) (i : Fin g) :
    1 ≤ dExp r degT i ∧ cExp r degT i * dExp r degT i = DExp r degT ∧ 1 ≤ cExp r degT i ∧
      2 ≤ q ^ DExp r degT := by
  sorry

theorem lemma_2_1_part1 {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v)
    (f : L →+ L) (b Q : ℝ) (hb : 1 < b) (hQ : 0 < Q) (lam : L → ℝ)
    (hlim : ∀ x, Tendsto (fun n => tateApprox v f b Q n x) atTop (𝓝 (lam x))) :
    (∀ x y, lam (x + y) ≤ max (lam x) (lam y)) ∧ (∀ x y, lam (x - y) ≤ max (lam x) (lam y)) ∧
      (∀ x, lam (-x) = lam x) ∧ (∀ ω, lam ω = 0 → ∀ x, lam (x + ω) = lam x) := by
  sorry

theorem lemma_2_1_part2 {G ι : Type*} [AddCommGroup G] (s : Finset ι) (w : ι → ℝ)
    (lam : ι → G → ℝ) (hw : ∀ v ∈ s, 0 ≤ w v) (hnn : ∀ v ∈ s, ∀ x, 0 ≤ lam v x)
    (hadd : ∀ v ∈ s, ∀ x y, lam v (x + y) ≤ max (lam v x) (lam v y))
    (hneg : ∀ v ∈ s, ∀ x, lam v (-x) = lam v x) :
    (∀ P Q, ∑ v ∈ s, w v * lam v (P + Q) ≤ ∑ v ∈ s, w v * lam v P + ∑ v ∈ s, w v * lam v Q) ∧
      (∀ P Q, ∑ v ∈ s, w v * lam v (P - Q) ≤ ∑ v ∈ s, w v * lam v P + ∑ v ∈ s, w v * lam v Q) ∧
      (∀ P, ∑ v ∈ s, w v * lam v (-P) = ∑ v ∈ s, w v * lam v P) ∧
      (∀ ζ, ∑ v ∈ s, w v * lam v ζ = 0 →
        ∀ P, ∑ v ∈ s, w v * lam v (P + ζ) = ∑ v ∈ s, w v * lam v P) := by
  sorry

theorem lemma_2_3 {Y : Type*} [TopologicalSpace Y] [T1Space Y] [IrreducibleSpace Y] [Infinite Y]
    (hcount : {Z : Set Y | IsClosed Z}.Countable) (h : Y → ℝ) (hnn : ∀ P, 0 ≤ h P) :
    List.TFAE
      [∃ P : ℕ → Y, Dense (Set.range P) ∧ Tendsto (fun n => h (P n)) atTop (𝓝 0),
       essMin h = 0,
       ∃ P : ℕ → Y, IsGenericSeq P ∧ Tendsto (fun n => h (P n)) atTop (𝓝 0)] := by
  sorry

theorem step_3_3_power_mean {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) (a : Fin M → ℝ)
    (ha : ∀ ν, 0 ≤ a ν) (hsum : 1 / 2 ≤ ∑ ν, a ν) (B : ℝ) (hB : (M : ℝ) ≤ B) :
    (1 / 2 : ℝ) ^ N / B ^ (N - 1) ≤ ∑ ν, a ν ^ N := by
  sorry

theorem step_3_4_weight_bound {N g : ℕ} (hN : 2 ≤ N) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i)
    (I : Finset (Fin g)) (J : Finset (Fin (N - 1) × Fin g))
    (hIJ : (Finset.univ : Finset (Fin (N - 1))) ×ˢ I ⊆ J) (m dd : ℕ) (hIcard : I.card = m)
    (hJcard : J.card = N * m - dd) (hdm : dd < m) :
    (N - 1) * ∑ i ∈ I, d i + 1 ≤ ∑ ji ∈ J, d ji.2 := by
  sorry

theorem step_3_4_contradiction (c C₂ q : ℝ) (hc : 0 < c) (hC : 0 < C₂) (hq : 1 < q) (a b : ℕ)
    (hab : a + 1 ≤ b)
    (hbound : ∀ L : ℕ, 1 ≤ L → c * (q ^ (a * L))⁻¹ ≤ C₂ * (q ^ (b * L))⁻¹) : False := by
  sorry

theorem lemma_4_2_coefficients_vanish (m : ℕ) (x : ℕ → ℝ)
    (hvanish : ∀ lam : ℚ, 0 < lam →
      ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * (lam : ℝ) ^ k * x k = 0) :
    ∀ k ≤ m + 1, x k = 0 := by
  sorry

theorem step_4_2_1_frobenius_descent {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (q e n : ℕ) (a : K) (b : ℕ → K) (x : K) :
    a ^ p ^ e * x ^ p ^ e + ∑ k ∈ Finset.Icc 1 n, b k ^ p ^ e * (x ^ p ^ e) ^ q ^ k =
      (a * x + ∑ k ∈ Finset.Icc 1 n, b k * x ^ q ^ k) ^ p ^ e := by
  sorry

theorem prop_4_3_part3_exponents (p r₁ r₂ degT D c₁ c₂ e₁ e₂ : ℕ) (hp : 1 ≤ p) (hr₁ : 1 ≤ r₁)
    (hdeg : 1 ≤ degT) (hc₁ : c₁ * (r₁ * degT) = D) (hc₂ : c₂ * (r₂ * degT) = D)
    (hrank : r₁ * p ^ (max e₁ e₂ - e₁) = r₂ * p ^ (max e₁ e₂ - e₂)) {R : Type*} [Monoid R]
    (t : R) :
    c₁ * p ^ e₁ = c₂ * p ^ e₂ ∧ p ^ max e₁ e₂ ∣ c₁ * p ^ e₁ ∧
      (t ^ (c₁ * p ^ e₁ / p ^ max e₁ e₂)) ^ p ^ (max e₁ e₂ - e₁) = t ^ c₁ ∧
      (t ^ (c₁ * p ^ e₁ / p ^ max e₁ e₂)) ^ p ^ (max e₁ e₂ - e₂) = t ^ c₂ := by
  sorry

theorem prop_1_3_part2_rank_classes {g : ℕ} (p : ℕ) (r : Fin g → ℕ) :
    Equivalence (rankRel p r) ∧
      ∀ i j : Fin g, ∀ e₁ e₂ : ℕ,
        r i * p ^ (max e₁ e₂ - e₁) = r j * p ^ (max e₁ e₂ - e₂) → rankRel p r i j := by
  sorry

theorem prop_1_3_part3_equal_ranks {g : ℕ} (r : Fin g → ℕ) (degT p r₀ : ℕ) (hr₀ : 1 ≤ r₀)
    (hr : ∀ i, r i = r₀) (hdeg : 1 ≤ degT) (hp : 2 ≤ p) :
    (∀ i, cExp r degT i = 1) ∧
      ∀ e₁ e₂ : ℕ, r₀ * p ^ (max e₁ e₂ - e₁) = r₀ * p ^ (max e₁ e₂ - e₂) → e₁ = e₂ := by
  sorry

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
    Dense (T : Set G) := by
  sorry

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
      {P ∈ X \ ⋃₀ {W | Special W ∧ W ⊆ X ∧ W.Nontrivial} | h P < ε} ⊆ T := by
  sorry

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
      Tendsto (fun n => h (P n)) atTop (𝓝 0) := by
  sorry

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
    ∃ ζ ∈ prodTors φ, ∃ h ∈ H, x₀ = ζ + h := by
  sorry

theorem lemma_4_2_final_step {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IrreducibleSpace H] (trans : ∀ P : H, Continuous fun Q => P + Q)
    (T : AddSubgroup H) (dense : Dense (T : Set H)) (h L M : H → ℝ)
    (nonneg : ∀ P, 0 ≤ h P) (sub : ∀ P Q, h (P - Q) ≤ h P + h Q)
    (splitHeight : ∀ P, h P = L P + M P) (zero : ∀ P ∈ T, L P = 0)
    (ε : ℝ) (hε : 0 < ε)
    (domination : ∀ η : ℚ, 0 < η → ∃ Z : Set H, IsClosed Z ∧ Z ≠ univ ∧
      ∀ P ∉ Z, M P ≤ 1 / ε * L P + 2 * (η : ℝ) / ε) :
    ∀ P ∈ T, h P = 0 := by
  sorry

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
      ∀ Z : Set Y, IsClosed Z → Z ⊂ (H : Set Y) → {n | v n - u n ∈ Z}.Finite := by
  sorry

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
      X = (fun x => ζ + x) '' (H : Set (Fin g → M)) := by
  sorry

theorem tate_limit_polynomial {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (hv : IsNonarchimedean v) (f : L →+ L) (b : ℝ) (hb : 1 < b)
    (q D : ℕ) (hq : 2 ≤ q) (hD : 1 ≤ D) (a : L) (c : ℕ → L) (hlead : c D ≠ 0)
    (hf : ∀ x, f x = a * x + ∑ k ∈ Finset.Icc 1 D, c k * x ^ (q ^ k)) :
    ∃ (lam : L → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ x, Tendsto (fun n => tateApprox v f b ((q ^ D : ℕ) : ℝ) n x) atTop (𝓝 (lam x))) ∧
      (∀ x, |logPlus b (v x) - lam x| ≤ C) ∧
      (∀ x y, lam (x + y) ≤ max (lam x) (lam y)) ∧
      (∀ x y, lam (x - y) ≤ max (lam x) (lam y)) ∧
      (∀ x, lam (-x) = lam x) ∧ (∀ ω, lam ω = 0 → ∀ x, lam (x + ω) = lam x) := by
  sorry

theorem powers_injective {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (t : A) (ht : Transcendental F t) : ∀ m n : ℕ, t ^ m = t ^ n → m = n := by
  sorry

theorem lemma_2_1_height_comparison {V : Type*} (bad : Finset V) (B : V → ℝ)
    (hb : ∀ v, 0 ≤ B v) (good : ∀ v ∉ bad, B v = 0)
    {W : V → Type*} (support : Finset V) (places : ∀ v, Finset (W v))
    (weight localWeil localCanonical : ∀ v, W v → ℝ)
    (nonneg : ∀ v ∈ support, ∀ w ∈ places v, 0 ≤ weight v w)
    (normalized : ∀ v ∈ support, ∑ w ∈ places v, weight v w = 1)
    (bound : ∀ v ∈ support, ∀ w ∈ places v, |localWeil v w - localCanonical v w| ≤ B v) :
    |(∑ v ∈ support, ∑ w ∈ places v, weight v w * localWeil v w) -
      (∑ v ∈ support, ∑ w ∈ places v, weight v w * localCanonical v w)| ≤
        ∑ v ∈ bad, B v := by
  sorry

end BogomolovDrinfeld
