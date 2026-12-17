-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BogomolovDrinfeld.Proofs.Heights
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Local Tate limits

The lower-order terms are bounded by a constant times the radius to one
less than the top degree. The ultrametric inequality in both directions
then controls the one-step error on the positive logarithmic scale.
Adding and subtracting a fixed correction before division gives a
decreasing upper sequence and an increasing lower sequence.
-/

public section

namespace BogomolovDrinfeld

open Function Filter Topology Set

variable {L : Type*} [Field L]

/-- A uniform estimate for the terms below the leading degree. -/
theorem lowerTermsEstimate (v : AbsoluteValue L ℝ) (f : L →+ L)
    (q D : ℕ) (hq : 2 ≤ q) (hD : 1 ≤ D) (a : L) (c : ℕ → L)
    (hf : ∀ x, f x = a * x + ∑ k ∈ Finset.Icc 1 D, c k * x ^ (q ^ k)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x,
      v (f x - c D * x ^ (q ^ D)) ≤ A * max 1 (v x) ^ (q ^ D - 1) := by
  let s := (Finset.Icc 1 D).erase D
  have htop : D ∈ Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨hD, le_rfl⟩
  refine ⟨v a + ∑ k ∈ s, v (c k), add_nonneg (v.nonneg _) (Finset.sum_nonneg
    (fun _ _ => v.nonneg _)), ?_⟩
  intro x
  have hr : 1 ≤ max 1 (v x) := le_max_left _ _
  have hd : 1 < q ^ D := one_lt_pow₀ (show 1 < q from hq) (Nat.ne_of_gt hD)
  have hlin : v x ≤ max 1 (v x) ^ (q ^ D - 1) := calc
    v x ≤ max 1 (v x) := le_max_right _ _
    _ = max 1 (v x) ^ 1 := (pow_one _).symm
    _ ≤ _ := pow_le_pow_right₀ hr (by omega)
  have dec : f x - c D * x ^ (q ^ D) = a * x + ∑ k ∈ s, c k * x ^ (q ^ k) := by
    rw [hf, ← Finset.sum_erase_add _ _ htop, ← add_assoc, add_sub_cancel_right]
  rw [dec, add_mul, Finset.sum_mul]
  apply (v.add_le _ _).trans
  refine add_le_add ?_ ((v.sum_le _ _).trans (Finset.sum_le_sum ?_))
  · rw [v.map_mul]
    exact mul_le_mul_of_nonneg_left hlin (v.nonneg _)
  · intro k hk
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hk
    have hlt := Nat.pow_lt_pow_right (show 1 < q from hq)
      (lt_of_le_of_ne (Finset.mem_Icc.mp hi).2 hne)
    rw [v.map_mul, v.map_pow]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (v.nonneg _) (le_max_right 1 (v x)) _).trans
        (pow_le_pow_right₀ hr (by omega))) (v.nonneg _)

/-- Multiplicative estimates for the radii, valid also on the unit ball. -/
theorem radiusComparison (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v)
    (f : L →+ L) {d : ℕ} (hd : 1 < d) {u : L} (hu : u ≠ 0)
    {A : ℝ} (ha : 0 ≤ A)
    (tail : ∀ x, v (f x - u * x ^ d) ≤ A * max 1 (v x) ^ (d - 1)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x,
      max 1 (v (f x)) ≤ B * max 1 (v x) ^ d ∧ max 1 (v x) ^ d ≤ B * max 1 (v (f x)) := by
  have hp := v.pos hu
  let B := max (max 1 (v u + A)) (max (v u)⁻¹ ((A / v u) ^ d))
  have hB : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hsum : v u + A ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hinv : (v u)⁻¹ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hpow : (A / v u) ^ d ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro x
  have h1 : 1 ≤ max 1 (v x) := le_max_left _ _
  have h2 : 1 ≤ max 1 (v (f x)) := le_max_left _ _
  have hr := one_le_pow₀ (n := d) h1
  constructor
  · refine max_le (one_le_mul_of_one_le_of_one_le hB hr) ?_
    calc
      v (f x) = v (u * x ^ d + (f x - u * x ^ d)) := by rw [add_sub_cancel]
      _ ≤ v (u * x ^ d) + v (f x - u * x ^ d) := v.add_le _ _
      _ ≤ (v u + A) * max 1 (v x) ^ d := by
        rw [add_mul, v.map_mul, v.map_pow]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) d) hp.le)
          ((tail x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (Nat.sub_le _ _)) ha))
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hr)
  · have hlow : B ≤ B * max 1 (v (f x)) := le_mul_of_one_le_right (zero_le_one.trans hB) h2
    rcases le_total (v x) 1 with hsmall | hbig
    · rw [max_eq_left hsmall, one_pow]
      exact hB.trans hlow
    rw [max_eq_right hbig]
    have hlead : v u * v x ^ d ≤ max (v (f x)) (v (f x - u * x ^ d)) := by
      have hj := hv (f x) (-(f x - u * x ^ d))
      rw [← sub_eq_add_neg, sub_sub_cancel, v.map_mul, v.map_pow, v.map_neg] at hj
      exact hj
    rcases le_max_iff.mp hlead with hdom | hind
    · exact ((le_inv_mul_iff₀ hp).mpr (hdom.trans (le_max_right _ _))).trans
        (mul_le_mul_of_nonneg_right hinv (zero_le_one.trans h2))
    · have hmul := hind.trans (tail x)
      rw [max_eq_right hbig] at hmul
      have hx : v x ≤ A / v u := by
        apply (le_div_iff₀' hp).mpr
        apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le hbig) (d - 1))
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
        exact hmul
      exact (pow_le_pow_left₀ (v.nonneg x) hx d).trans (hpow.trans hlow)

/-- Positive logarithm in terms of the truncated radius. -/
theorem logPlus_radius {b t : ℝ} (hb : 1 < b) (ht : 0 ≤ t) :
    logPlus b t = Real.logb b (max 1 t) := by
  unfold logPlus
  rcases le_total t 1 with h | h
  · rw [max_eq_left h, Real.logb_one, max_eq_left (Real.logb_nonpos hb ht h)]
  · rw [max_eq_right h, max_eq_right (Real.logb_nonneg hb h)]

/-- Passing from multiplicative to additive comparison. -/
theorem positiveLogComparison (v : AbsoluteValue L ℝ) (f : L →+ L)
    {b B : ℝ} (hb : 1 < b) (hB : 1 ≤ B) {d : ℕ}
    (bounds : ∀ x, max 1 (v (f x)) ≤ B * max 1 (v x) ^ d ∧
      max 1 (v x) ^ d ≤ B * max 1 (v (f x))) (x : L) :
    |logPlus b (v (f x)) - (d : ℝ) * logPlus b (v x)| ≤ Real.logb b B := by
  have hf : 0 < max 1 (v (f x)) := zero_lt_one.trans_le (le_max_left _ _)
  have hx : 0 < max 1 (v x) ^ d := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) d
  have h₁ := Real.logb_le_logb_of_le hb hf (bounds x).1
  have h₂ := Real.logb_le_logb_of_le hb hx (bounds x).2
  have hpos := (zero_lt_one.trans_le hB).ne'
  rw [Real.logb_mul hpos hx.ne', Real.logb_pow] at h₁
  rw [Real.logb_mul hpos hf.ne', Real.logb_pow] at h₂
  rw [logPlus_radius hb (v.nonneg _), logPlus_radius hb (v.nonneg _)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The corrected upper approximants decrease when the one-step
expansion error is bounded and the degree is at least two. -/
theorem corrected_antitone {u : ℕ → ℝ} {d E : ℝ} (hd : 2 ≤ d) (he : 0 ≤ E)
    (upper : ∀ n, u (n+1) - d * u n ≤ E) :
    Antitone (fun n : ℕ => (u n + E) / d ^ n) := by
  have hp : 0 < d := by linarith
  apply antitone_nat_of_succ_le
  intro n
  rw [div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _), pow_succ', ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_pos hp _).le
  linarith [upper n, mul_le_mul_of_nonneg_right hd he]

/-- A bounded one-step error gives convergence and the same bound on
the distance from the initial value. -/
theorem corrected_convergence {u : ℕ → ℝ} {d E : ℝ} (hd : 2 ≤ d) (he : 0 ≤ E)
    (hu : ∀ n, 0 ≤ u n) (step : ∀ n, |u (n+1) - d * u n| ≤ E) :
    ∃ l : ℝ, Tendsto (fun n => u n / d ^ n) atTop (𝓝 l) ∧ |u 0 - l| ≤ E := by
  have hp : 1 < d := by linarith
  have hpos : 0 < d := zero_lt_one.trans hp
  let U := fun n : ℕ => (u n + E) / d ^ n
  have dec : Antitone U := corrected_antitone hd he (fun n => (abs_le.mp (step n)).2)
  have bdd : BddBelow (range U) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (add_nonneg (hu n) he) (pow_pos hpos _).le
  have ht := tendsto_atTop_ciInf dec bdd
  have hz := (tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop E
  let l := ⨅ n, U n
  have lim : Tendsto (fun n => u n / d ^ n) atTop (𝓝 l) := by
    simpa only [l, U, add_div, add_sub_cancel_right, sub_zero] using ht.sub hz
  refine ⟨l, lim, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hle : l ≤ u 0 + E := by
      simpa only [U, pow_zero, div_one] using (ciInf_le bdd (0 : ℕ) : l ≤ U 0)
    linarith
  · have neg := corrected_antitone (u := fun n => -u n) hd he (fun n => by
      have := (abs_le.mp (step n)).1
      linarith)
    have hle : -l ≤ -u 0 + E := by
      have haux : Tendsto (fun n => (-u n + E) / d ^ n) atTop (𝓝 (-l)) := by
        simpa only [add_div, neg_div, add_zero] using lim.neg.add hz
      exact le_of_tendsto' haux fun n => by simpa using neg (Nat.zero_le n)
    linarith

theorem tate_limit_polynomial_proof {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (hv : IsNonarchimedean v) (f : L →+ L) (b : ℝ) (hb : 1 < b)
    (q D : ℕ) (hq : 2 ≤ q) (hD : 1 ≤ D) (a : L) (c : ℕ → L) (hlead : c D ≠ 0)
    (hf : ∀ x, f x = a * x + ∑ k ∈ Finset.Icc 1 D, c k * x ^ (q ^ k)) :
    ∃ (lam : L → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ x, Tendsto (fun n => tateApprox v f b ((q ^ D : ℕ) : ℝ) n x) atTop (𝓝 (lam x))) ∧
      (∀ x, |logPlus b (v x) - lam x| ≤ C) ∧
      (∀ x y, lam (x + y) ≤ max (lam x) (lam y)) ∧
      (∀ x y, lam (x - y) ≤ max (lam x) (lam y)) ∧
      (∀ x, lam (-x) = lam x) ∧ (∀ ω, lam ω = 0 → ∀ x, lam (x + ω) = lam x) := by
  have hd : 1 < q ^ D := one_lt_pow₀ (show 1 < q from hq) (Nat.ne_of_gt hD)
  have hd' : 2 ≤ ((q ^ D : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ q ^ D from hd)
  obtain ⟨A, ha, htail⟩ := lowerTermsEstimate v f q D hq hD a c hf
  obtain ⟨B, hB, bounds⟩ := radiusComparison v hv f hd hlead ha htail
  have hE := Real.logb_nonneg hb hB
  have pointwise (x : L) : ∃ l : ℝ,
      Tendsto (fun n => tateApprox v f b ((q ^ D : ℕ) : ℝ) n x) atTop (𝓝 l) ∧
      |logPlus b (v x) - l| ≤ Real.logb b B := by
    let u (n : ℕ) := logPlus b (v (f^[n] x))
    apply corrected_convergence (u := u) hd' hE (fun _ => le_max_left _ _)
    intro n
    unfold u
    rw [iterate_succ_apply']
    exact positiveLogComparison v f hb hB bounds _
  choose lam hl using pointwise
  exact ⟨lam, Real.logb b B, hE, fun x => (hl x).1, fun x => (hl x).2,
    lemma_2_1_part1_proof v hv f b _ hb (by linarith : 0 < ((q ^ D : ℕ) : ℝ)) lam
      (fun x => (hl x).1)⟩

end BogomolovDrinfeld
