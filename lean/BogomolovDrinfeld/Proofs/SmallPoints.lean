-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A finite cover of the small points

The proof descends through closed subsets. In the irreducible case,
a proper torsion closure has a positive height gap in its complement.
Otherwise a sequence of small points outside that closure would force
either the whole set to be special or a contradiction on a smaller set.
-/

public section

open Set TopologicalSpace Filter Topology

namespace BogomolovDrinfeld

variable {G : Type*} [TopologicalSpace G] [NoetherianSpace G]
  {h : G → ℝ} {special : Set G → Prop}

/-- The finite cover with its height threshold. -/
theorem smallPointsCover [Countable G] {T : Set G}
    (zero : ∀ x ∈ T, h x = 0)
    (nonneg : ∀ x, 0 ≤ h x)
    (geometry : ∀ Y, special Y → IsClosed Y ∧ IsIrreducible Y ∧ Y ⊆ closure (Y ∩ T))
    (classify : ∀ Y : Set G, IsClosed Y → IsIrreducible Y →
      (∃ u : ℕ → G, (∀ n, u n ∈ Y) ∧ Y ⊆ closure (range u) ∧
        Tendsto (fun n => h (u n)) atTop (𝓝 0)) → special Y)
    (X : Closeds G) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : Set (Set G), F.Finite ∧
      (∀ Y ∈ F, special Y ∧ Y ⊆ X) ∧ {x ∈ (X : Set G) | h x < ε} ⊆ ⋃₀ F := by
  apply wellFounded_lt.induction X
  clear X
  intro X ih
  rcases eq_or_ne X ⊥ with rfl | hX
  · exact ⟨1, zero_lt_one, ∅, finite_empty, by simp, by simp⟩
  by_cases hI : IsPreirreducible (X : Set G)
  · have hir : IsIrreducible (X : Set G) := ⟨Closeds.coe_nonempty.2 hX, hI⟩
    let Z : Closeds G := ⟨closure ((X : Set G) ∩ T), isClosed_closure⟩
    have hzx : Z ≤ X := closure_minimal inter_subset_left X.2
    have denseSpecial (hs : special X) : X ≤ Z := (geometry X hs).2.2
    by_cases hd : X ≤ Z
    · have hne := closure_nonempty_iff.mp (show (closure ((X : Set G) ∩ T)).Nonempty from
        hir.1.mono hd)
      obtain ⟨u, hu⟩ := ((X : Set G) ∩ T).to_countable.exists_eq_range hne
      have hu' : ∀ n, u n ∈ (X : Set G) ∩ T := range_subset_iff.mp hu.ge
      have hs : special X := by
        apply classify X X.2 hir
        refine ⟨u, fun n => (hu' n).1, ?_, ?_⟩
        · rw [← hu]
          exact hd
        · have hz (n : ℕ) : h (u n) = 0 := zero _ (hu' n).2
          simp_rw [hz]
          exact tendsto_const_nhds
      refine ⟨1, zero_lt_one, {↑X}, finite_singleton _, ?_, ?_⟩
      · rintro Y (rfl : Y = (X : Set G))
        exact ⟨hs, Subset.rfl⟩
      · exact fun x hx => mem_sUnion.mpr ⟨_, mem_singleton _, hx.1⟩
    have gap : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ (X : Set G), h x < δ → x ∈ Z := by
      by_contra! hn
      have choosePt (n : ℕ) : ∃ x ∈ (X : Set G), h x < 1 / ((n : ℝ) + 1) ∧ x ∉ Z :=
        hn _ (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
      choose u hu using choosePt
      have small : Tendsto (fun n => h (u n)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat (fun n => nonneg _) (fun n => (hu n).2.1.le)
      let Y : Closeds G := ⟨closure (range u), isClosed_closure⟩
      have hyx : Y ≤ X := closure_minimal (range_subset_iff.mpr (fun n => (hu n).1)) X.2
      have hlt : Y < X := lt_of_le_not_ge hyx fun hxy => hd (denseSpecial
        (classify X X.2 hir ⟨u, fun n => (hu n).1, hxy, small⟩))
      obtain ⟨ε, hε, F, _, hs, hc⟩ := ih Y hlt
      obtain ⟨n, hn⟩ := (small.eventually_lt_const hε).exists
      obtain ⟨W, hw, hmem⟩ := mem_sUnion.mp (hc ⟨subset_closure (mem_range_self n), hn⟩)
      have hsub : W ∩ T ⊆ (X : Set G) ∩ T := fun _ hx => ⟨hyx ((hs W hw).2 hx.1), hx.2⟩
      exact (hu n).2.2 (closure_mono hsub ((geometry W (hs W hw).1).2.2 hmem))
    obtain ⟨δ, hδ, hsub⟩ := gap
    obtain ⟨ε, hε, F, hF, hs, hc⟩ := ih Z (lt_of_le_not_ge hzx hd)
    refine ⟨min δ ε, lt_min hδ hε, F, hF, fun Y hY =>
      ⟨(hs Y hY).1, (hs Y hY).2.trans hzx⟩, fun x hx => hc ?_⟩
    exact ⟨hsub x hx.1 (lt_min_iff.mp hx.2).1, (lt_min_iff.mp hx.2).2⟩
  · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hI
    obtain ⟨A, B, hA, hB, hcover, hnA, hnB⟩ := hI
    lift A to Closeds G using hA
    lift B to Closeds G using hB
    obtain ⟨ε, hε, F, hF, hFs, hFc⟩ := ih (X ⊓ A) (inf_lt_left.mpr (show ¬ X ≤ A from hnA))
    obtain ⟨δ, hδ, E, hE, hEs, hEc⟩ := ih (X ⊓ B) (inf_lt_left.mpr (show ¬ X ≤ B from hnB))
    refine ⟨min ε δ, lt_min hε hδ, F ∪ E, hF.union hE, ?_, ?_⟩
    · rintro Y (hY | hY)
      · exact ⟨(hFs Y hY).1, fun _ hx => ((hFs Y hY).2 hx).1⟩
      · exact ⟨(hEs Y hY).1, fun _ hx => ((hEs Y hY).2 hx).1⟩
    · rw [sUnion_union]
      intro x hx
      rcases hcover hx.1 with ha | hb
      · exact Or.inl (hFc ⟨⟨hx.1, ha⟩, (lt_min_iff.mp hx.2).1⟩)
      · exact Or.inr (hEc ⟨⟨hx.1, hb⟩, (lt_min_iff.mp hx.2).2⟩)

/-- A finite special cover of all sufficiently small points also controls
every special subset, by torsion density. The nontrivial members cover
exactly the positive-dimensional locus. -/
theorem finiteSpecialLoci [Countable G]
    (nonneg : ∀ x, 0 ≤ h x)
    {T : Set G}
    (zero : ∀ x ∈ T, h x = 0)
    (geometry : ∀ Y, special Y → IsClosed Y ∧ IsIrreducible Y ∧ Y ⊆ closure (Y ∩ T))
    (classify : ∀ Y : Set G, IsClosed Y → IsIrreducible Y →
      (∃ u : ℕ → G, (∀ n, u n ∈ Y) ∧ Y ⊆ closure (range u) ∧
        Tendsto (fun n => h (u n)) atTop (𝓝 0)) → special Y)
    {X : Set G} (hX : IsClosed X) :
    ∃ F : Set (Set G), F.Finite ∧ (∀ Y ∈ F, special Y ∧ Y ⊆ X) ∧
      closure (X ∩ T) = ⋃₀ F ∧
      ⋃₀ {Y | special Y ∧ Y ⊆ X} = ⋃₀ F ∧
      ⋃₀ {Y | special Y ∧ Y ⊆ X ∧ Y.Nontrivial} = ⋃₀ {Y ∈ F | Y.Nontrivial} ∧
      IsClosed (⋃₀ {Y ∈ F | Y.Nontrivial}) ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ X \ ⋃₀ F, ε ≤ h x) ∧
        {x ∈ X \ ⋃₀ {Y ∈ F | Y.Nontrivial} | h x < ε} =
          (X \ ⋃₀ {Y ∈ F | Y.Nontrivial}) ∩ T ∧
        ((X \ ⋃₀ {Y ∈ F | Y.Nontrivial}) ∩ T).Finite := by
  classical
  obtain ⟨ε, hε, F, hF, hs, hc⟩ := smallPointsCover zero nonneg geometry classify ⟨X, hX⟩
  have hcl : ∀ Y ∈ F, IsClosed Y := fun Y hY => (geometry Y (hs Y hY).1).1
  have hT : X ∩ T ⊆ ⋃₀ F := fun x hx => hc ⟨hx.1, (zero x hx.2).trans_lt hε⟩
  have hleft : closure (X ∩ T) ⊆ ⋃₀ F := closure_minimal hT (hF.isClosed_sUnion hcl)
  have hright : ⋃₀ {Y | special Y ∧ Y ⊆ X} ⊆ closure (X ∩ T) :=
    sUnion_subset fun Y hY =>
      (geometry Y hY.1).2.2.trans (closure_mono (fun _ hx => ⟨hY.2 hx.1, hx.2⟩))
  have hsub : ⋃₀ F ⊆ ⋃₀ {Y | special Y ∧ Y ⊆ X} := sUnion_mono (fun Y => hs Y)
  have hpos : ⋃₀ {Y | special Y ∧ Y ⊆ X ∧ Y.Nontrivial} = ⋃₀ {Y ∈ F | Y.Nontrivial} := by
    apply Subset.antisymm
    · apply sUnion_subset
      rintro Y ⟨hsY, hYX, hnt⟩
      have hcover : Y ⊆ ⋃₀ F :=
        ((subset_sUnion_of_mem (show Y ∈ {Y | special Y ∧ Y ⊆ X} from ⟨hsY, hYX⟩)).trans
          hright).trans hleft
      obtain ⟨Z, hz, hyz⟩ := isIrreducible_iff_sUnion_isClosed.mp
        (geometry Y hsY).2.1 hF.toFinset (by simpa using hcl) (by simpa using hcover)
      exact hyz.trans (subset_sUnion_of_mem ⟨hF.mem_toFinset.mp hz, hnt.mono hyz⟩)
    · exact sUnion_mono fun Y hY => ⟨(hs Y hY.1).1, (hs Y hY.1).2, hY.2⟩
  refine ⟨F, hF, hs, hleft.antisymm (hsub.trans hright), (hright.trans hleft).antisymm hsub,
    hpos, (hF.sep _).isClosed_sUnion (fun Y hY => hcl Y hY.1), ε, hε,
    fun x hx => le_of_not_gt fun hlt => hx.2 (hc ⟨hx.1, hlt⟩), ?_, ?_⟩
  · apply Subset.antisymm
    · rintro x ⟨hx, hlt⟩
      obtain ⟨Y, hY, hxY⟩ := mem_sUnion.mp (hc ⟨hx.1, hlt⟩)
      have hsing : Y.Subsingleton := not_nontrivial_iff.mp fun hnt =>
        hx.2 (mem_sUnion.mpr ⟨Y, ⟨hY, hnt⟩, hxY⟩)
      obtain ⟨y, hy, hty⟩ := closure_nonempty_iff.mp
        (show (closure (Y ∩ T)).Nonempty from ⟨x, (geometry Y (hs Y hY).1).2.2 hxY⟩)
      exact ⟨hx, (hsing hy hxY) ▸ hty⟩
    · exact fun x hx => ⟨hx.1, (zero x hx.2).trans_lt hε⟩
  · apply ((hF.sep (fun Y => ¬ Y.Nontrivial)).sUnion
      (fun _ hY => (not_nontrivial_iff.mp hY.2).finite)).subset
    rintro x ⟨hx, ht⟩
    obtain ⟨Y, hY, hxY⟩ := mem_sUnion.mp (hT ⟨hx.1, ht⟩)
    exact mem_sUnion.mpr ⟨Y, ⟨hY, fun hnt => hx.2 (mem_sUnion.mpr ⟨Y, ⟨hY, hnt⟩, hxY⟩)⟩, hxY⟩

end BogomolovDrinfeld
