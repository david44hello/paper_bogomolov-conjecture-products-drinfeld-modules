-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BogomolovDrinfeld.Defs.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace BogomolovDrinfeld

theorem step_3_3_power_mean_proof {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) (a : Fin M → ℝ)
    (ha : ∀ ν, 0 ≤ a ν) (hsum : 1 / 2 ≤ ∑ ν, a ν) (B : ℝ) (hB : (M : ℝ) ≤ B) :
    (1 / 2 : ℝ) ^ N / B ^ (N - 1) ≤ ∑ ν, a ν ^ N := by
  have hBpos : 0 < B := lt_of_lt_of_le (by exact_mod_cast hM) hB
  have hmean := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ (f := a)
    (show 1 ≤ (N : ℝ) by exact_mod_cast hN) (fun i _ => ha i)
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hN] at hmean
  simp only [Real.rpow_natCast, Finset.card_univ, Fintype.card_fin] at hmean
  rw [div_le_iff₀' (pow_pos hBpos _)]
  exact (pow_le_pow_left₀ (by norm_num) hsum N).trans
    (hmean.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hB _)
      (Finset.sum_nonneg fun i _ => pow_nonneg (ha i) _)))

theorem step_3_4_weight_bound_proof {N g : ℕ} (hN : 2 ≤ N) (d : Fin g → ℕ) (hd : ∀ i, 1 ≤ d i)
    (I : Finset (Fin g)) (J : Finset (Fin (N - 1) × Fin g))
    (hIJ : (Finset.univ : Finset (Fin (N - 1))) ×ˢ I ⊆ J) (m dd : ℕ) (hIcard : I.card = m)
    (hJcard : J.card = N * m - dd) (hdm : dd < m) :
    (N - 1) * ∑ i ∈ I, d i + 1 ≤ ∑ ji ∈ J, d ji.2 := by
  have hcard : ((Finset.univ : Finset (Fin (N - 1))) ×ˢ I).card < J.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hIcard, hJcard]
    have heq : (N - 1) * m + m = N * m := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ N)]
    omega
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hlt := Finset.sum_lt_sum_of_subset (f := fun ji : Fin (N - 1) × Fin g => d ji.2)
    hIJ hx hx'
    (Nat.lt_of_succ_le (hd x.2)) (fun _ _ _ => Nat.zero_le _)
  simpa [Finset.sum_product, smul_eq_mul] using Nat.succ_le_of_lt hlt

theorem step_3_4_contradiction_proof (c C₂ q : ℝ) (hc : 0 < c) (hC : 0 < C₂) (hq : 1 < q) (a b : ℕ)
    (hab : a + 1 ≤ b)
    (hbound : ∀ L : ℕ, 1 ≤ L → c * (q ^ (a * L))⁻¹ ≤ C₂ * (q ^ (b * L))⁻¹) : False := by
  have hqpos : 0 < q := zero_lt_one.trans hq
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C₂ / c) hq
  let L := n + 1
  have hlarge : C₂ < c * q ^ L :=
    (div_lt_iff₀' hc).mp (hn.trans_le (pow_le_pow_right₀ hq.le (Nat.le_succ n)))
  have hle : c / q ^ (a * L) ≤ C₂ / q ^ ((a + 1) * L) := by
    calc
      _ ≤ C₂ / q ^ (b * L) := by simpa only [div_eq_mul_inv] using hbound L (Nat.succ_pos n)
      _ ≤ _ := div_le_div_of_nonneg_left hC.le (pow_pos hqpos _)
        (pow_le_pow_right₀ hq.le (Nat.mul_le_mul_right L hab))
  rw [div_le_div_iff₀ (pow_pos hqpos _) (pow_pos hqpos _),
    add_mul, one_mul, pow_add, mul_comm (q ^ (a * L)), ← mul_assoc] at hle
  exact (mul_lt_mul_of_pos_right hlarge (pow_pos hqpos (a * L))).not_ge hle

end BogomolovDrinfeld
