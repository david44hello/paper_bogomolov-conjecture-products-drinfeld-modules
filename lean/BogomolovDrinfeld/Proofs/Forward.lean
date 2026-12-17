-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BogomolovDrinfeld.Proofs.Bridges

/-!
# The forward implication

The translate and stability theorems enter as separate hypotheses.
For a nontrivial set the two generic sequences are constructed in turn.
For a singleton, constancy of the original sequence suffices.
-/

public section

namespace BogomolovDrinfeld

open Filter Topology Set TopologicalSpace

theorem theorem_1_1_one_imp_three_proof {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M]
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
  by_cases hnt : X.Nontrivial
  · have : Countable (Closeds (Fin g → M)) := countable_closed_sets hcount
    have hsmall := denseSublevels_of_denseSequence hcl hir hP hd hPlim
    obtain ⟨x₀, H, hX⟩ := thm31 hnt
      (generic_of_denseSublevels hcl hir (fun z _ => nonneg z) hsmall)
    obtain ⟨hH, hi⟩ := closed_irreducible_of_coset trans hX hcl hir
    have hn : (H : Set (Fin g → M)).Nontrivial := nontrivial_of_image (fun x => x₀ + x) _
      (hX ▸ hnt)
    obtain ⟨v, _, hv, _, hlim, hg⟩ := theorem_1_1_small_differences_proof hcount trans H x₀ h
      nonneg sub X hX hcl hir P hP hd hPlim
    have hs := thm41 H hH hi hn ⟨fun n => v n - P n, hv, hlim, fun Z hc hz => by
      simpa only [← Nat.cofinite_eq_atTop, eventually_cofinite, not_not] using hg Z hc hz⟩
    obtain ⟨hsurj, data⟩ := quotients H hH hi hs
    obtain ⟨w, K, D, C, hD, poly, north, rat⟩ := data x₀
    have stable : ∀ x ∈ H, Sendo φ t c x ∈ H := by
      intro x hx
      exact (show Sendo φ t c x ∈ (H : Set (Fin g → M)) from hs ▸ mem_image_of_mem _ hx)
    have fibre (n : ℕ) : P n - x₀ ∈ H := by
      obtain ⟨y, hy, he⟩ := (show P n ∈ (fun x => x₀ + x) '' (H : Set (Fin g → M))
        from hX ▸ hP n)
      rw [← he, add_sub_cancel_left]
      exact hy
    obtain ⟨ζ, hζ, y, hy, he⟩ := theorem_5_1_of_inputs_proof φ t c hc ht H stable hsurj
      h Q w K north hWeil D C B hD scale bound poly x₀ rat P fibre hPlim
    refine ⟨ζ, hζ, H, hH, hi, hs, ?_⟩
    rw [hX, he]
    apply Subset.antisymm
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨y + a, H.add_mem hy ha, (add_assoc ζ y a).symm⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨-y + a, H.add_mem (H.neg_mem hy) ha, by
        change ζ + y + (-y + a) = ζ + a
        rw [add_assoc, add_neg_cancel_left]⟩
  · have hs := not_nontrivial_iff.mp hnt
    have hcst (n : ℕ) : P n = P 0 := hs (hP n) (hP 0)
    have hz : h (P 0) = 0 := by
      apply tendsto_nhds_unique _ hPlim
      simpa only [show (fun n => h (P n)) = (fun _ : ℕ => h (P 0)) from
        funext fun n => congrArg h (hcst n)] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => h (P 0)) atTop (𝓝 (h (P 0))))
    have hx : X = {P 0} := by
      exact Subset.antisymm (fun _ hy => hs hy (hP 0)) (singleton_subset_iff.mpr (hP 0))
    refine ⟨P 0, zero _ hz, ⊥, ?_⟩
    simp only [AddSubgroup.coe_bot, isClosed_singleton, isIrreducible_singleton, image_singleton,
      map_zero, hx, add_zero, and_self]

end BogomolovDrinfeld
