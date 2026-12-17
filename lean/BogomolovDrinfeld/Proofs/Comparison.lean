-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BogomolovDrinfeld.Defs.Basic
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Distinct powers of the parameter and the global height error -/

public section

namespace BogomolovDrinfeld

open Polynomial in
theorem powers_injective_proof {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (t : A) (ht : Transcendental F t) : ∀ m n : ℕ, t ^ m = t ^ n → m = n := by
  intro m n h
  have hX : (X : F[X]) ^ m = X ^ n := (transcendental_iff_injective.mp ht) (by simpa using h)
  simpa only [natDegree_X_pow] using congrArg natDegree hX

/-- The normalization is per base place. Neither the support nor the
number of places in an extension enters the final bound. -/
theorem lemma_2_1_height_comparison_proof {V : Type*} (bad : Finset V) (B : V → ℝ)
    (hb : ∀ v, 0 ≤ B v) (good : ∀ v ∉ bad, B v = 0)
    {W : V → Type*} (support : Finset V) (places : ∀ v, Finset (W v))
    (weight localWeil localCanonical : ∀ v, W v → ℝ)
    (nonneg : ∀ v ∈ support, ∀ w ∈ places v, 0 ≤ weight v w)
    (normalized : ∀ v ∈ support, ∑ w ∈ places v, weight v w = 1)
    (bound : ∀ v ∈ support, ∀ w ∈ places v, |localWeil v w - localCanonical v w| ≤ B v) :
    |(∑ v ∈ support, ∑ w ∈ places v, weight v w * localWeil v w) -
      (∑ v ∈ support, ∑ w ∈ places v, weight v w * localCanonical v w)| ≤
        ∑ v ∈ bad, B v := by
  classical
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (g := B) ?_).trans ?_
  · intro v hv
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ w ∈ places v, weight v w * B v := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (nonneg v hv w hw)]
        exact mul_le_mul_of_nonneg_left (bound v hv w hw) (nonneg v hv w hw)
      _ = B v := by rw [← Finset.sum_mul, normalized v hv, one_mul]
  · calc
      ∑ v ∈ support, B v ≤ ∑ v ∈ support ∪ bad, B v :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun v _ _ => hb v)
      _ = ∑ v ∈ bad, B v := (Finset.sum_subset Finset.subset_union_right
        (fun v _ hv => good v hv)).symm

end BogomolovDrinfeld
