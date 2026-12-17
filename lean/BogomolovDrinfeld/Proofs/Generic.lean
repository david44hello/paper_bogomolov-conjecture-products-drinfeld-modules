-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Real

/-!
# Essential minimum and generic small sequences

All closures are in the ambient space. In the supremum we use proper
closed subsets of the closed set under consideration. Extended values
allow the order operations to be taken in a complete lattice.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped ENNReal

namespace BogomolovDrinfeld

variable {G : Type*} [TopologicalSpace G] {X : Set G} {h : G → ℝ}

/-- Positive sublevels are dense exactly when the height can be made
arbitrarily small off each proper closed subset. -/
theorem denseSublevels_iff_avoid (hX : IsClosed X) :
    (∀ ε : ℝ, 0 < ε → X ⊆ closure {x ∈ X | h x < ε}) ↔
    (∀ Z : Set G, IsClosed Z → Z ⊂ X → ∀ ε : ℝ, 0 < ε → ∃ x ∈ X \ Z, h x < ε) := by
  constructor
  · intro hd Z hZ hz ε hε
    by_contra! hn
    exact hz.2 ((hd ε hε).trans (closure_minimal (fun x hx => by
      by_contra hxZ
      exact (hn x ⟨hx.1, hxZ⟩).not_gt hx.2) hZ))
  · intro ha ε hε
    by_contra hn
    have hsub : closure {x ∈ X | h x < ε} ⊆ X := closure_minimal (fun _ hx => hx.1) hX
    obtain ⟨x, hx, hlt⟩ := ha _ isClosed_closure ⟨hsub, hn⟩ ε hε
    exact hx.2 (subset_closure ⟨hx.1, hlt⟩)

/-- The literal supremum of infima is zero exactly for dense positive sublevels. -/
theorem essentialZero_iff_denseSublevels (hX : IsClosed X) :
    (⨆ (Z : Set G) (_ : IsClosed Z) (_ : Z ⊂ X), ⨅ x ∈ X \ Z, ENNReal.ofReal (h x)) = 0 ↔
    ∀ ε : ℝ, 0 < ε → X ⊆ closure {x ∈ X | h x < ε} := by
  rw [denseSublevels_iff_avoid hX]
  simp only [iSup_eq_bot, ← ENNReal.bot_eq_zero, iInf_eq_bot, iInf_lt_iff]
  constructor
  · intro hm Z hZ hz ε hε
    obtain ⟨x, hx, hlt⟩ := hm Z hZ hz _ (ENNReal.ofReal_pos.mpr hε)
    exact ⟨x, hx, (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt⟩
  · intro ha Z hZ hz b hb
    obtain ⟨ε, _, hε, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
    have hpos := ENNReal.ofReal_pos.mp hε
    obtain ⟨x, hx, hl⟩ := ha Z hZ hz ε hpos
    exact ⟨x, hx, ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hl).trans hlt⟩

/-- If a small sequence is dense, no tail can be trapped in a proper
closed set. The finite initial segment outside it would provide a
second closed set, violating irreducibility. -/
theorem denseSublevels_of_denseSequence [T1Space G] (hX : IsClosed X)
    (hi : IsIrreducible X) {u : ℕ → G} (hu : ∀ n, u n ∈ X)
    (hd : X ⊆ closure (range u)) (ht : Tendsto (fun n => h (u n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → X ⊆ closure {x ∈ X | h x < ε} := by
  apply (denseSublevels_iff_avoid hX).mpr
  intro Z hZ hz ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_lt_const hε)
  by_contra! hn
  have tail : ∀ n ≥ N, u n ∈ Z := by
    intro n hge
    by_contra hout
    exact (hn _ ⟨hu n, hout⟩).not_gt (hN n hge)
  let E := (u '' Iio N) \ Z
  have hE : IsClosed E := ((finite_Iio N).image u).sdiff.isClosed
  have hc : range u ⊆ Z ∪ E := by
    rintro _ ⟨n, rfl⟩
    by_cases huZ : u n ∈ Z
    · exact Or.inl huZ
    · exact Or.inr ⟨⟨n, lt_of_not_ge (fun hge => huZ (tail n hge)), rfl⟩, huZ⟩
  have he := isPreirreducible_iff_isClosed_union_isClosed.mp hi.2 Z E hZ hE
    (hd.trans (closure_minimal hc (hZ.union hE)))
  exact (he.resolve_left hz.2 (hu N)).2 (tail N le_rfl)

/-- Enumerate the proper closed subsets and avoid increasingly many of them. -/
theorem generic_of_denseSublevels [Countable (Closeds G)] (hX : IsClosed X)
    (hi : IsIrreducible X) (hn : ∀ x ∈ X, 0 ≤ h x)
    (hd : ∀ ε : ℝ, 0 < ε → X ⊆ closure {x ∈ X | h x < ε}) :
    ∃ u : ℕ → G, (∀ n, u n ∈ X) ∧ Tendsto (fun n => h (u n)) atTop (𝓝 0) ∧
      ∀ Z : Set G, IsClosed Z → Z ⊂ X → ∀ᶠ n in atTop, u n ∉ Z := by
  classical
  let D := {Z : Closeds G // (Z : Set G) ⊂ X}
  have : Nonempty D := ⟨⟨⟨∅, isClosed_empty⟩, empty_ssubset.mpr hi.1⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat D
  let Z : ℕ → Set G := fun n => (e n).1
  let E : ℕ → Set G := fun n => ⋃₀ (Z '' Iic n)
  have hE (n : ℕ) : IsClosed (E n) ∧ E n ⊂ X := by
    have hf := (finite_Iic n).image Z
    have hc : ∀ Y ∈ Z '' Iic n, IsClosed Y := by
      rintro _ ⟨m, _, rfl⟩
      exact (e m).1.2
    refine ⟨hf.isClosed_sUnion hc, sUnion_subset ?_, ?_⟩
    · rintro _ ⟨m, _, rfl⟩
      exact (e m).2.1
    · intro hsub
      obtain ⟨Y, hY, hxy⟩ := isIrreducible_iff_sUnion_isClosed.mp hi hf.toFinset
        (by simpa using hc) (by simpa only [hf.coe_toFinset] using hsub)
      obtain ⟨m, _, rfl⟩ := hf.mem_toFinset.mp hY
      exact (e m).2.2 hxy
  have choosePt (n : ℕ) : ∃ x ∈ X \ E n, h x < 1 / ((n : ℝ) + 1) :=
    (denseSublevels_iff_avoid hX).mp hd _ (hE n).1 (hE n).2 _
      (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  choose u hu using choosePt
  refine ⟨u, fun n => (hu n).1.1, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => hn _ (hu n).1.1)
      (fun n => (hu n).2.le)
  · intro Y hY hy
    obtain ⟨m, hm⟩ := he ⟨⟨Y, hY⟩, hy⟩
    have heq : Z m = Y := congrArg (fun d : D => (d.1 : Set G)) hm
    exact (eventually_ge_atTop m).mono fun n hmn hyn =>
      (hu n).1.2 (mem_sUnion.mpr ⟨Y, ⟨m, hmn, heq⟩, hyn⟩)

/-- An eventually avoiding sequence is dense in the closed set. -/
theorem dense_of_generic (hX : IsClosed X) {u : ℕ → G}
    (hu : ∀ n, u n ∈ X)
    (hg : ∀ Z : Set G, IsClosed Z → Z ⊂ X → ∀ᶠ n in atTop, u n ∉ Z) :
    closure (range u) = X := by
  have hs := closure_minimal (range_subset_iff.mpr hu) hX
  apply hs.antisymm
  by_contra hn
  obtain ⟨n, hn'⟩ := (hg _ isClosed_closure ⟨hs, hn⟩).exists
  exact hn' (subset_closure (mem_range_self n))

/-- The three equivalent smallness criteria, valid also for a singleton. -/
theorem smallSequenceCriteria [T1Space G] [Countable (Closeds G)]
    (hX : IsClosed X) (hi : IsIrreducible X) (hn : ∀ x ∈ X, 0 ≤ h x) :
    ((∃ u : ℕ → G, (∀ n, u n ∈ X) ∧ closure (range u) = X ∧
        Tendsto (fun n => h (u n)) atTop (𝓝 0)) ↔
      (⨆ (Z : Set G) (_ : IsClosed Z) (_ : Z ⊂ X), ⨅ x ∈ X \ Z, ENNReal.ofReal (h x)) = 0) ∧
    ((⨆ (Z : Set G) (_ : IsClosed Z) (_ : Z ⊂ X), ⨅ x ∈ X \ Z, ENNReal.ofReal (h x)) = 0 ↔
      ∃ u : ℕ → G, (∀ n, u n ∈ X) ∧ Tendsto (fun n => h (u n)) atTop (𝓝 0) ∧
        ∀ Z : Set G, IsClosed Z → Z ⊂ X → ∀ᶠ n in atTop, u n ∉ Z) := by
  rw [essentialZero_iff_denseSublevels hX]
  constructor
  · constructor
    · rintro ⟨u, hu, hd, ht⟩
      exact denseSublevels_of_denseSequence hX hi hu hd.ge ht
    · intro hd
      obtain ⟨u, hu, ht, hg⟩ := generic_of_denseSublevels hX hi hn hd
      exact ⟨u, hu, dense_of_generic hX hu hg, ht⟩
  · refine ⟨generic_of_denseSublevels hX hi hn, ?_⟩
    rintro ⟨u, hu, ht, hg⟩
    exact denseSublevels_of_denseSequence hX hi hu (dense_of_generic hX hu hg).ge ht

end BogomolovDrinfeld
