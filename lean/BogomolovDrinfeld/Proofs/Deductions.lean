-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BogomolovDrinfeld.Defs.Basic
public import BogomolovDrinfeld.Proofs.Generic
public import BogomolovDrinfeld.Proofs.SmallPoints
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.List.TFAE

/-! # Density, torsion translates and the height gap -/

public section

namespace BogomolovDrinfeld

open Filter Function Topology Set TopologicalSpace
open scoped ENNReal

theorem lemma_2_3_proof {Y : Type*} [TopologicalSpace Y] [T1Space Y] [IrreducibleSpace Y] [Infinite Y]
    (hcount : {Z : Set Y | IsClosed Z}.Countable) (h : Y → ℝ) (hnn : ∀ P, 0 ≤ h P) :
    List.TFAE
      [∃ P : ℕ → Y, Dense (Set.range P) ∧ Tendsto (fun n => h (P n)) atTop (𝓝 0),
       essMin h = 0,
       ∃ P : ℕ → Y, IsGenericSeq P ∧ Tendsto (fun n => h (P n)) atTop (𝓝 0)] := by
  have : Countable {Z : Set Y | IsClosed Z} := hcount.to_subtype
  have : Countable (Closeds Y) := by
    let f : Closeds Y → {Z : Set Y | IsClosed Z} := fun Z => ⟨Z, Z.2⟩
    have hin : Injective f := fun _ _ heq => SetLike.coe_injective (congrArg Subtype.val heq)
    exact hin.countable
  have hc := smallSequenceCriteria (h := h) isClosed_univ (IrreducibleSpace.isIrreducible_univ Y)
    (fun x _ => hnn x)
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  refine ⟨?_, ?_, List.tfae_singleton _⟩
  · simpa only [essMin, dense_iff_closure_eq, mem_univ, true_and, implies_true,
      ssubset_univ_iff, Set.mem_sdiff] using hc.1
  · simpa only [essMin, IsGenericSeq, mem_univ, true_and, implies_true, ssubset_univ_iff,
      Set.mem_sdiff, ← Nat.cofinite_eq_atTop, eventually_cofinite, not_not, and_comm] using hc.2

/-- The coordinate action after iteration. -/
theorem Sendo_iterate_apply {A M : Type*} [CommRing A] [AddCommGroup M] {g : ℕ}
    (φ : Fin g → A →+* AddMonoid.End M) (t : A) (c : Fin g → ℕ)
    (n : ℕ) (z : Fin g → M) (i : Fin g) :
    (⇑(Sendo φ t c))^[n] z i = φ i (t ^ (c i * n)) (z i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', Nat.mul_succ, Nat.add_comm, pow_add, map_mul]
    change φ i (t ^ c i) ((⇑(Sendo φ t c))^[n] z i) = φ i (t ^ c i) (φ i _ (z i))
    rw [ih]

/-- A repeated orbit value gives a nonzero annihilator in each coordinate. -/
theorem prodTors_of_repeat {A M : Type*} [CommRing A] [AddCommGroup M] {g : ℕ}
    {φ : Fin g → A →+* AddMonoid.End M} {t : A} {c : Fin g → ℕ} (hc : ∀ i, 1 ≤ c i)
    (ht : ∀ m n : ℕ, t ^ m = t ^ n → m = n)
    {a b : ℕ} (hba : b < a) {z : Fin g → M}
    (rep : (⇑(Sendo φ t c))^[a] z = (⇑(Sendo φ t c))^[b] z) : z ∈ prodTors φ := by
  intro i
  refine ⟨t ^ (c i * a) - t ^ (c i * b), ?_, ?_⟩
  · exact sub_ne_zero.mpr fun heq => (Nat.mul_lt_mul_of_pos_left hba (hc i)).ne'
      (ht _ _ heq)
  · rw [map_sub]
    change φ i (t ^ (c i * a)) (z i) - φ i (t ^ (c i * b)) (z i) = 0
    rw [← Sendo_iterate_apply φ t c a z i, ← Sendo_iterate_apply φ t c b z i, rep, sub_self]

theorem theorem_5_1_proof {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] {g : ℕ}
    (φ : Fin g → A →+* AddMonoid.End M) (t : A) (c : Fin g → ℕ) (hc : ∀ i, 1 ≤ c i)
    (ht : ∀ m n : ℕ, t ^ m = t ^ n → m = n)
    (H : AddSubgroup (Fin g → M)) (hSH : ∀ x ∈ H, Sendo φ t c x ∈ H)
    (hsurj : ∀ a b : ℕ, b < a → ∀ y ∈ H,
      ∃ x ∈ H, (⇑(Sendo φ t c))^[a] x - (⇑(Sendo φ t c))^[b] x = y)
    (hhat : (Fin g → M) → ℝ) (Q : ℝ) (hW : (Fin g → M) ⧸ H → ℝ)
    (Krat : Set ((Fin g → M) ⧸ H)) (hNorth : ∀ B : ℝ, {y ∈ Krat | hW y ≤ B}.Finite)
    (Dρ C : ℝ)
    (hineq : ∀ (z : Fin g → M) (k : ℕ),
      hW (QuotientAddGroup.mk ((⇑(Sendo φ t c))^[k] z)) ≤ Dρ * Q ^ k * hhat z + C)
    (x₀ : Fin g → M)
    (hKrat : ∀ k : ℕ,
      (QuotientAddGroup.mk ((⇑(Sendo φ t c))^[k] x₀) : (Fin g → M) ⧸ H) ∈ Krat)
    (P : ℕ → Fin g → M) (hP : ∀ n, P n - x₀ ∈ H)
    (hPlim : Tendsto (fun n => hhat (P n)) atTop (𝓝 0)) :
    ∃ ζ ∈ prodTors φ, ∃ h ∈ H, x₀ = ζ + h := by
  let S := Sendo φ t c
  let u : ℕ → (Fin g → M) ⧸ H := fun k => QuotientAddGroup.mk (S^[k] x₀)
  have stable : MapsTo S (H : Set (Fin g → M)) H := fun x hx => hSH x hx
  have same (k n : ℕ) : (QuotientAddGroup.mk (S^[k] (P n)) : (Fin g → M) ⧸ H) = u k := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [← iterate_map_sub]
    exact stable.iterate k (hP n)
  have bound (k : ℕ) : hW (u k) ≤ C := by
    have hl : Tendsto (fun n => Dρ * Q ^ k * hhat (P n) + C) atTop (𝓝 C) := by
      simpa only [mul_zero, zero_add] using (hPlim.const_mul (Dρ * Q ^ k)).add_const C
    apply ge_of_tendsto' hl
    intro n
    rw [← same k n]
    exact hineq (P n) k
  have hm : MapsTo u univ {y ∈ Krat | hW y ≤ C} := fun k _ => ⟨hKrat k, bound k⟩
  obtain ⟨b, _, a, _, hba, rep⟩ := infinite_univ.exists_lt_map_eq_of_mapsTo hm (hNorth C)
  have hd : S^[a] x₀ - S^[b] x₀ ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp rep.symm
  obtain ⟨y, hy, he⟩ := hsurj a b hba _ hd
  refine ⟨x₀ - y, prodTors_of_repeat hc ht hba ?_, y, hy, (sub_add_cancel x₀ y).symm⟩
  rw [iterate_map_sub, iterate_map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp he.symm

theorem theorem_1_1_three_imp_one_proof {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [Countable Y]
    (htrans : ∀ ζ : Y, Continuous fun x => ζ + x) (h : Y → ℝ) (T : AddSubgroup Y)
    (hT : ∀ P ∈ T, h P = 0) (H : AddSubgroup Y)
    (prop52 : (H : Set Y) ⊆ closure ((H : Set Y) ∩ T)) (ζ : Y) (hζ : ζ ∈ T) :
    ∃ P : ℕ → Y, (∀ n, P n ∈ (fun x => ζ + x) '' (H : Set Y)) ∧
      (fun x => ζ + x) '' (H : Set Y) ⊆ closure (Set.range P) ∧
      Tendsto (fun n => h (P n)) atTop (𝓝 0) := by
  let D := (H : Set Y) ∩ T
  let f : Y → Y := fun x => ζ + x
  have hn : D.Nonempty := ⟨0, H.zero_mem, T.zero_mem⟩
  obtain ⟨P, hp⟩ := (f '' D).to_countable.exists_eq_range (hn.image f)
  refine ⟨P, ?_, ?_, ?_⟩
  · exact range_subset_iff.mp (hp ▸ (image_mono (show D ⊆ H from inter_subset_left) :
      f '' D ⊆ f '' (H : Set Y)))
  · rw [← hp]
    exact (image_mono prop52).trans (image_closure_subset_closure_image (htrans ζ))
  · have hz (n : ℕ) : h (P n) = 0 := by
      obtain ⟨x, hx, he⟩ := (show P n ∈ f '' D from hp.symm ▸ mem_range_self n)
      exact hT _ (he ▸ T.add_mem hζ hx.2)
    simp_rw [hz]
    exact tendsto_const_nhds

theorem theorem_1_2_proof {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.NoetherianSpace Y]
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
  classical
  obtain ⟨F, hF, hs, ht, hall, hpos, hcl, ε, hε, gap, heq, hfin⟩ :=
    finiteSpecialLoci hnn (fun x hx => (hT x).mp hx) prop52
      (fun Z hc hi => (thm11 Z hc hi).mp) hX
  have hF' : ∀ W ∈ hF.toFinset, Special W ∧ W ⊆ X := by simpa using hs
  have hunion : ⋃₀ F = ⋃ W ∈ hF.toFinset, W := by
    simp only [sUnion_eq_biUnion, hF.mem_toFinset]
  have hplus := hF.sep (fun Y => Y.Nontrivial)
  have hplusUnion : ⋃₀ {Y ∈ F | Y.Nontrivial} = ⋃ W ∈ hplus.toFinset, W := by
    simp only [sUnion_eq_biUnion, hplus.mem_toFinset, mem_ofPred_eq]
  refine ⟨⟨hF.toFinset, hF', ht.trans hunion⟩, ⟨hF.toFinset, hF', hall.trans hunion⟩,
    ?_, ⟨hplus.toFinset, ?_, hpos.trans hplusUnion⟩, ?_, ε, hε, ?_, ?_, ?_⟩
  · rw [hall, ← ht]
    exact isClosed_closure
  · intro W hW
    obtain ⟨hw, hnt⟩ := hplus.mem_toFinset.mp hW
    exact ⟨(hs W hw).1, (hs W hw).2, hnt⟩
  · rwa [hpos]
  · rwa [hall]
  · rwa [hpos, heq]
  · rw [hpos, heq]
    exact inter_subset_right

end BogomolovDrinfeld
