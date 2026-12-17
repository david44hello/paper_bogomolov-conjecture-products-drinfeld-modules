-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BogomolovDrinfeld.Defs.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

public section

namespace BogomolovDrinfeld

open Filter Topology

private lemma h1_logPlus_le {b u t : ℝ} (hb : 1 < b) (hu : 0 ≤ u) (hut : u ≤ t) :
    logPlus b u ≤ logPlus b t := by
  rcases hu.eq_or_lt with rfl | hpos
  · rw [logPlus, logPlus, Real.logb_zero, max_self]
    exact le_max_left _ _
  · exact max_le_max_left _ (Real.logb_le_logb_of_le hb hpos hut)

private lemma h1_translate_of_zero {G : Type*} [AddCommGroup G] (h : G → ℝ)
    (hadd : ∀ x y, h (x + y) ≤ h x + h y) (hneg : ∀ x, h (-x) = h x) :
    ∀ z, h z = 0 → ∀ x, h (x + z) = h x := by
  intro z hz x
  apply le_antisymm
  · simpa only [hz, add_zero] using hadd x z
  · simpa only [add_neg_cancel_right, hneg, hz, add_zero] using hadd (x + z) (-z)

theorem lemma_2_1_part1_proof {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v)
    (f : L →+ L) (b Q : ℝ) (hb : 1 < b) (hQ : 0 < Q) (lam : L → ℝ)
    (hlim : ∀ x, Tendsto (fun n => tateApprox v f b Q n x) atTop (𝓝 (lam x))) :
    (∀ x y, lam (x + y) ≤ max (lam x) (lam y)) ∧ (∀ x y, lam (x - y) ≤ max (lam x) (lam y)) ∧
      (∀ x, lam (-x) = lam x) ∧ (∀ ω, lam ω = 0 → ∀ x, lam (x + ω) = lam x) := by
  have hnn (x : L) : 0 ≤ lam x := by
    apply ge_of_tendsto (hlim x)
    exact Eventually.of_forall fun n => div_nonneg (le_max_left _ _) (pow_nonneg hQ.le n)
  have hadd (x y : L) : lam (x + y) ≤ max (lam x) (lam y) := by
    refine le_of_tendsto_of_tendsto' (hlim (x + y)) ((hlim x).max (hlim y)) fun n => ?_
    unfold tateApprox
    rw [iterate_map_add, max_div_div_right (pow_nonneg hQ.le n)]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hQ.le n)
    rcases le_max_iff.mp (hv ((⇑f)^[n] x) ((⇑f)^[n] y)) with hx | hy
    · exact le_max_of_le_left (h1_logPlus_le hb (v.nonneg _) hx)
    · exact le_max_of_le_right (h1_logPlus_le hb (v.nonneg _) hy)
  have hneg (x : L) : lam (-x) = lam x := by
    apply tendsto_nhds_unique (hlim (-x))
    simpa only [tateApprox, iterate_map_neg, v.map_neg] using hlim x
  refine ⟨hadd, ?_, hneg, h1_translate_of_zero lam ?_ hneg⟩
  · intro x y
    simpa only [sub_eq_add_neg, hneg] using hadd x (-y)
  · exact fun x y => (hadd x y).trans (max_le_add_of_nonneg (hnn x) (hnn y))

theorem lemma_2_1_part2_proof {G ι : Type*} [AddCommGroup G] (s : Finset ι) (w : ι → ℝ)
    (lam : ι → G → ℝ) (hw : ∀ v ∈ s, 0 ≤ w v) (hnn : ∀ v ∈ s, ∀ x, 0 ≤ lam v x)
    (hadd : ∀ v ∈ s, ∀ x y, lam v (x + y) ≤ max (lam v x) (lam v y))
    (hneg : ∀ v ∈ s, ∀ x, lam v (-x) = lam v x) :
    (∀ P Q, ∑ v ∈ s, w v * lam v (P + Q) ≤ ∑ v ∈ s, w v * lam v P + ∑ v ∈ s, w v * lam v Q) ∧
      (∀ P Q, ∑ v ∈ s, w v * lam v (P - Q) ≤ ∑ v ∈ s, w v * lam v P + ∑ v ∈ s, w v * lam v Q) ∧
      (∀ P, ∑ v ∈ s, w v * lam v (-P) = ∑ v ∈ s, w v * lam v P) ∧
      (∀ ζ, ∑ v ∈ s, w v * lam v ζ = 0 →
        ∀ P, ∑ v ∈ s, w v * lam v (P + ζ) = ∑ v ∈ s, w v * lam v P) := by
  let H (P : G) := ∑ v ∈ s, w v * lam v P
  have hsum (P Q : G) : H (P + Q) ≤ H P + H Q := by
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((hadd v hv P Q).trans (max_le_add_of_nonneg (hnn v hv P) (hnn v hv Q))) (hw v hv)
  have heven (P : G) : H (-P) = H P := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hneg v hv]
  refine ⟨hsum, ?_, heven, h1_translate_of_zero H hsum heven⟩
  intro P Q
  change H (P - Q) ≤ H P + H Q
  simpa only [sub_eq_add_neg, heven] using hsum P (-Q)

open Polynomial in
theorem lemma_4_2_coefficients_vanish_proof (m : ℕ) (x : ℕ → ℝ)
    (hvanish : ∀ lam : ℚ, 0 < lam →
      ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * (lam : ℝ) ^ k * x k = 0) :
    ∀ k ≤ m + 1, x k = 0 := by
  let p : ℝ[X] := ∑ k ∈ Finset.range (m + 2), monomial k (((m + 1).choose k : ℝ) * x k)
  have hp : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    apply ((Set.Ioi_infinite (0 : ℚ)).image (Rat.cast_injective (α := ℝ)).injOn).mono
    rintro _ ⟨q, hq, rfl⟩
    change p.eval (q : ℝ) = 0
    rw [← hvanish q hq]
    unfold p
    rw [eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_monomial, mul_right_comm]
  intro k hk
  have hmem : k ∈ Finset.range (m + 2) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hc : ((m + 1).choose k : ℝ) * x k = 0 := by
    simpa only [p, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', ite_eq_left hmem, coeff_zero]
      using congrArg (fun f : ℝ[X] => f.coeff k) hp
  have hpos : 0 < ((m + 1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  exact (mul_eq_zero.mp hc).resolve_left hpos.ne'

end BogomolovDrinfeld
