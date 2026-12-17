-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BogomolovDrinfeld.Proofs.Quotient
public import BogomolovDrinfeld.Proofs.Deductions
import Mathlib.Tactic.Linarith

/-! # From quotient estimates and torsion density to the coset statements -/

public section

namespace BogomolovDrinfeld

open Filter Function Topology Set TopologicalSpace

/-- The quotient estimate at all iterates follows from a polynomial Weil
height estimate, uniform height comparison and one-step scaling. -/
theorem quotient_estimate {G : Type*} [AddCommGroup G] (S : G →+ G)
    (H : AddSubgroup G) (h hWeil : G → ℝ) (w : G ⧸ H → ℝ) (Q D C B : ℝ) (hD : 0 ≤ D)
    (scale : ∀ z, h (S z) = Q * h z) (bound : ∀ z, |hWeil z - h z| ≤ B)
    (poly : ∀ z, w (QuotientAddGroup.mk z) ≤ D * hWeil z + C) (z : G) (k : ℕ) :
    w (QuotientAddGroup.mk (S^[k] z)) ≤ D * Q ^ k * h z + (D * B + C) := by
  have hle : hWeil (S^[k] z) ≤ h (S^[k] z) + B :=
    by rw [add_comm]; exact sub_le_iff_le_add.mp (abs_le.mp (bound _)).2
  apply (poly _).trans
  have hmul := mul_le_mul_of_nonneg_left hle hD
  rw [mul_add, height_iterate scale, ← mul_assoc] at hmul
  rw [← add_assoc]
  exact add_le_add hmul le_rfl

/-- Embed the subgroup-valued density statement in the ambient Zariski space. -/
theorem ambient_density {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    (T H : AddSubgroup Y) (hd : Dense ((T.comap H.subtype : AddSubgroup H) : Set H)) :
    (H : Set Y) ⊆ closure ((H : Set Y) ∩ T) := by
  have hm : MapsTo (fun x : H => (x : Y)) (T.comap H.subtype : Set H) ((H : Set Y) ∩ T) :=
    fun x hx => ⟨x.2, hx⟩
  exact fun y hy => hm.closure continuous_subtype_val (hd (⟨y, hy⟩ : H))

/-- The converse implication with torsion density derived from the
quotient hypotheses on the stable subgroup. -/
theorem theorem_1_1_three_imp_one_of_inputs_proof {Y W : Type*} [AddCommGroup Y] [TopologicalSpace Y]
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
  have comparison (z : H) : w (ρ z) ≤ D * h z + (D * CS + Cρ) := by
    have hb : hWeil z ≤ h z + CS := by
      rw [add_comm]
      exact sub_le_iff_le_add.mp (abs_le.mp (bound _)).2
    apply (poly z).trans
    rw [← add_assoc, ← mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hb hD) le_rfl
  apply theorem_1_1_three_imp_one_proof trans h T (fun x => (hT x).mp) H _ ζ hζ
  apply ambient_density T H
  have ht (z : H) : Continuous (fun u : H => z + u) :=
    ((trans z).comp continuous_subtype_val).subtype_mk (fun u => H.add_mem z.2 u.2)
  exact torsionDense (h := fun z : H => h z) ht comm proj surj onto ontoDiff components kerSub
    hq scale (fun z => nonneg z) (fun z => (hT z).mpr) hD comparison rationalInverse

/-- Subtracting a single small point is enough to transfer smallness
from a coset to the subgroup. Only fixed translations need be continuous. -/
theorem coset_small_sublevels {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    (trans : ∀ z : Y, Continuous fun u => z + u)
    (H : AddSubgroup Y) (x₀ : Y) (h : Y → ℝ)
    (sub : ∀ x y, h (x - y) ≤ h x + h y)
    (X : Set Y) (hX : X = (fun x => x₀ + x) '' (H : Set Y))
    (hd : ∀ ε : ℝ, 0 < ε → X ⊆ closure {x ∈ X | h x < ε}) :
    ∀ ε : ℝ, 0 < ε → (H : Set Y) ⊆ closure {x ∈ (H : Set Y) | h x < ε} := by
  intro ε hε z hz
  have half := hd (ε / 2) (half_pos hε)
  have hx : x₀ ∈ X := hX.symm ▸ ⟨0, H.zero_mem, add_zero x₀⟩
  obtain ⟨u, hu, hsmall⟩ := closure_nonempty_iff.mp
    (show (closure {x ∈ X | h x < ε / 2}).Nonempty from ⟨x₀, half hx⟩)
  obtain ⟨y, hy, rfl⟩ := (show u ∈ (fun x => x₀ + x) '' (H : Set Y) from hX ▸ hu)
  let f := fun v => v - (x₀ + y)
  have hcont : Continuous f := by
    simpa only [f, sub_eq_add_neg, add_comm] using trans (-(x₀ + y))
  have hmap : MapsTo f {x ∈ X | h x < ε / 2} {x ∈ (H : Set Y) | h x < ε} := by
    rintro v ⟨hv, hlt⟩
    refine ⟨?_, (sub v _).trans_lt ((add_lt_add hlt hsmall).trans_eq (add_halves ε))⟩
    obtain ⟨a, ha, rfl⟩ := (show v ∈ (fun x => x₀ + x) '' (H : Set Y) from hX ▸ hv)
    change x₀ + a - (x₀ + y) ∈ H
    rw [add_sub_add_left_eq_sub]
    exact H.sub_mem ha hy
  have hm : z + (x₀ + y) ∈ X := by
    rw [hX]
    exact ⟨z + y, H.add_mem hz hy, add_left_comm x₀ z y⟩
  simpa only [f, add_sub_cancel_right] using hmap.closure hcont (half hm)

theorem theorem_5_1_of_inputs_proof {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] {g : ℕ}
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
  exact theorem_5_1_proof φ t c hc ht H hSH hsurj hhat Q hW Krat hNorth Dρ (Dρ * CS + Cρ)
    (quotient_estimate (Sendo φ t c) H hhat hWeil hW Q Dρ Cρ CS hD scale bound poly)
    x₀ hKrat P hP hPlim

/-- Two points of a dense subgroup can avoid the exceptional closed set
while having a prescribed difference in the subgroup. -/
theorem avoid_pair {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IrreducibleSpace H] (trans : ∀ P : H, Continuous fun Q => P + Q)
    (T : AddSubgroup H) (dense : Dense (T : Set H))
    {Z : Set H} (hc : IsClosed Z) (hz : Z ≠ univ) (P : H) :
    ∃ Q ∈ T, Q ∉ Z ∧ P + Q ∉ Z := by
  let V := (fun Q => P + Q) ⁻¹' Z
  have hv : IsClosed V := hc.preimage (trans P)
  have hproper : ¬ univ ⊆ V := by
    intro hall
    apply hz
    apply eq_univ_of_forall
    intro y
    have hmem : P + (-P + y) ∈ Z := hall (mem_univ (-P + y))
    simpa only [add_neg_cancel_left] using hmem
  by_contra! hn
  have hsub : (T : Set H) ⊆ Z ∪ V := fun Q hQ => or_iff_not_imp_left.mpr (hn Q hQ)
  have hall : univ ⊆ Z ∪ V := by
    rw [← dense_iff_closure_eq.mp dense]
    exact closure_minimal hsub (hc.union hv)
  exact hproper ((isPreirreducible_iff_isClosed_union_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ H).2 Z V hc hv hall).resolve_left
      (ssubset_univ_iff.mpr hz).2)

theorem lemma_4_2_final_step_proof {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IrreducibleSpace H] (trans : ∀ P : H, Continuous fun Q => P + Q)
    (T : AddSubgroup H) (dense : Dense (T : Set H)) (h L M : H → ℝ)
    (nonneg : ∀ P, 0 ≤ h P) (sub : ∀ P Q, h (P - Q) ≤ h P + h Q)
    (splitHeight : ∀ P, h P = L P + M P) (zero : ∀ P ∈ T, L P = 0)
    (ε : ℝ) (hε : 0 < ε)
    (domination : ∀ η : ℚ, 0 < η → ∃ Z : Set H, IsClosed Z ∧ Z ≠ univ ∧
      ∀ P ∉ Z, M P ≤ 1 / ε * L P + 2 * (η : ℝ) / ε) :
    ∀ P ∈ T, h P = 0 := by
  intro P hP
  apply le_antisymm _ (nonneg _)
  by_contra! hp
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn (show (0 : ℝ) < h P * ε / 4 from
    div_pos (mul_pos hp hε) (by norm_num))
  obtain ⟨Z, hc, hz, hdom⟩ := domination η (by exact_mod_cast hη)
  obtain ⟨Q, hQ, hq, hpq⟩ := avoid_pair trans T dense hc hz P
  have hsmall (R : H) (hr : R ∈ T) (hout : R ∉ Z) : h R ≤ 2 * (η : ℝ) / ε := by
    rw [splitHeight, zero R hr, zero_add]
    simpa only [zero R hr, mul_zero, zero_add] using hdom R hout
  have hle := (sub (P + Q) Q).trans
    (add_le_add (hsmall _ (T.add_mem hP hQ) hpq) (hsmall _ hQ hq))
  rw [add_sub_cancel_right, ← add_div, le_div_iff₀ hε] at hle
  linarith

/-- Translation identifies the subgroup as a closed irreducible set. -/
theorem closed_irreducible_of_coset {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    (trans : ∀ z : Y, Continuous fun u => z + u)
    {H : AddSubgroup Y} {x₀ : Y} {X : Set Y} (hX : X = (fun x => x₀ + x) '' (H : Set Y))
    (hcl : IsClosed X) (hir : IsIrreducible X) :
    IsClosed (H : Set Y) ∧ IsIrreducible (H : Set Y) := by
  have heq : (fun z => -x₀ + z) '' X = (H : Set Y) := by
    rw [hX, image_image]
    simp only [neg_add_cancel_left, image_id']
  constructor
  · have hp : (fun z => x₀ + z) ⁻¹' X = (H : Set Y) := by
      rw [hX, preimage_image_eq _ (add_right_injective x₀)]
    exact hp ▸ hcl.preimage (trans x₀)
  · rw [← heq]
    exact hir.image _ (trans (-x₀)).continuousOn

theorem countable_closed_sets {Y : Type*} [TopologicalSpace Y]
    (hcount : {Z : Set Y | IsClosed Z}.Countable) : Countable (Closeds Y) := by
  have : Countable {Z : Set Y | IsClosed Z} := hcount.to_subtype
  let f : Closeds Y → {Z : Set Y | IsClosed Z} := fun Z => ⟨Z, Z.2⟩
  have hin : Injective f := fun _ _ heq => SetLike.coe_injective (congrArg Subtype.val heq)
  exact hin.countable

theorem theorem_1_1_small_differences_proof {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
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
  have : Countable (Closeds Y) := countable_closed_sets hcount
  obtain ⟨hH, hi⟩ := closed_irreducible_of_coset trans hX hcl hir
  have hs := coset_small_sublevels trans H x₀ h sub X hX
    (denseSublevels_of_denseSequence hcl hir hu hd ht)
  obtain ⟨w, hw, hwlim, hwgen⟩ := generic_of_denseSublevels hH hi (fun z _ => nonneg z) hs
  refine ⟨fun n => w n + u n, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [hX]
    obtain ⟨y, hy, hey⟩ := (show u n ∈ (fun x => x₀ + x) '' (H : Set Y) from hX ▸ hu n)
    exact ⟨w n + y, H.add_mem (hw n) hy,
      (add_left_comm x₀ (w n) y).trans (congrArg (w n + ·) hey)⟩
  · intro n
    rw [add_sub_cancel_right]
    exact hw n
  · have hneg : Tendsto (fun n => h (-(u n))) atTop (𝓝 0) := by
      have hzero : h 0 = 0 := by
        apply le_antisymm _ (nonneg _)
        have hl : Tendsto (fun n => h (u n) + h (u n)) atTop (𝓝 0) := by simpa using ht.add ht
        exact ge_of_tendsto' hl fun n => by simpa using sub (u n) (u n)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => nonneg _)
      exact fun n => by simpa [hzero] using sub 0 (u n)
    have hv : Tendsto (fun n => h (w n + u n)) atTop (𝓝 0) := by
      have hl : Tendsto (fun n => h (w n) + h (-(u n))) atTop (𝓝 0) := by simpa using hwlim.add hneg
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun n => nonneg _)
      exact fun n => by simpa only [sub_neg_eq_add] using sub (w n) (-(u n))
    simpa using hv.add ht
  · simpa only [add_sub_cancel_right] using hwlim
  · intro Z hc hz
    simpa only [add_sub_cancel_right, ← Nat.cofinite_eq_atTop, eventually_cofinite, not_not]
      using hwgen Z hc hz

end BogomolovDrinfeld
