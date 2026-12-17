-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BogomolovDrinfeld.Defs.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Nat.GCD.Basic

public section

namespace BogomolovDrinfeld

theorem setup_equal_degree_proof {g : ℕ} (r : Fin g → ℕ) (degT q : ℕ) (hr : ∀ i, 1 ≤ r i)
    (hdeg : 1 ≤ degT) (hq : 2 ≤ q) (i : Fin g) :
    1 ≤ dExp r degT i ∧ cExp r degT i * dExp r degT i = DExp r degT ∧ 1 ≤ cExp r degT i ∧
      2 ≤ q ^ DExp r degT := by
  have hd (j : Fin g) : 0 < dExp r degT j := Nat.mul_pos (hr j) hdeg
  have hD : DExp r degT ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun j _ => (hd j).ne'
  have hdiv : dExp r degT i ∣ DExp r degT := Finset.dvd_lcm (Finset.mem_univ i)
  exact ⟨hd i, Nat.div_mul_cancel hdiv,
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hD) hdiv) (hd i),
    one_lt_pow₀ (show 1 < q from hq) hD⟩

theorem step_4_2_1_frobenius_descent_proof {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (q e n : ℕ) (a : K) (b : ℕ → K) (x : K) :
    a ^ p ^ e * x ^ p ^ e + ∑ k ∈ Finset.Icc 1 n, b k ^ p ^ e * (x ^ p ^ e) ^ q ^ k =
      (a * x + ∑ k ∈ Finset.Icc 1 n, b k * x ^ q ^ k) ^ p ^ e := by
  simp only [← iterateFrobenius_def p e, map_add, map_sum, map_mul, map_pow]

theorem prop_4_3_part3_exponents_proof (p r₁ r₂ degT D c₁ c₂ e₁ e₂ : ℕ) (hp : 1 ≤ p) (hr₁ : 1 ≤ r₁)
    (hdeg : 1 ≤ degT) (hc₁ : c₁ * (r₁ * degT) = D) (hc₂ : c₂ * (r₂ * degT) = D)
    (hrank : r₁ * p ^ (max e₁ e₂ - e₁) = r₂ * p ^ (max e₁ e₂ - e₂)) {R : Type*} [Monoid R]
    (t : R) :
    c₁ * p ^ e₁ = c₂ * p ^ e₂ ∧ p ^ max e₁ e₂ ∣ c₁ * p ^ e₁ ∧
      (t ^ (c₁ * p ^ e₁ / p ^ max e₁ e₂)) ^ p ^ (max e₁ e₂ - e₁) = t ^ c₁ ∧
      (t ^ (c₁ * p ^ e₁ / p ^ max e₁ e₂)) ^ p ^ (max e₁ e₂ - e₂) = t ^ c₂ := by
  have he₁ := le_max_left e₁ e₂
  have he₂ := le_max_right e₁ e₂
  have hcr : c₁ * r₁ = c₂ * r₂ := by
    apply Nat.mul_right_cancel hdeg
    rw [mul_assoc, mul_assoc, hc₁, hc₂]
  have hm : c₁ * p ^ e₁ = c₂ * p ^ e₂ := by
    apply Nat.mul_right_cancel (Nat.mul_pos hr₁ (Nat.pow_pos hp (n := max e₁ e₂ - e₁)))
    calc
      c₁ * p ^ e₁ * (r₁ * p ^ (max e₁ e₂ - e₁)) = c₁ * r₁ * p ^ max e₁ e₂ := by
        rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le he₁]
      _ = c₂ * r₂ * p ^ max e₁ e₂ := by rw [hcr]
      _ = c₂ * p ^ e₂ * (r₁ * p ^ (max e₁ e₂ - e₁)) := by
        rw [hrank, mul_mul_mul_comm c₂ (p ^ e₂), ← pow_add, Nat.add_sub_of_le he₂]
  have hdiv : p ^ max e₁ e₂ ∣ c₁ * p ^ e₁ := by
    rcases le_total e₁ e₂ with h | h
    · rw [max_eq_right h, hm]
      exact dvd_mul_left _ _
    · rw [max_eq_left h]
      exact dvd_mul_left _ _
  have hpow (e c : ℕ) (he : e ≤ max e₁ e₂) (hc : c₁ * p ^ e₁ = c * p ^ e) :
      (t ^ (c₁ * p ^ e₁ / p ^ max e₁ e₂)) ^ p ^ (max e₁ e₂ - e) = t ^ c := by
    rw [← pow_mul]
    congr 1
    apply Nat.mul_right_cancel (Nat.pow_pos hp (n := e))
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he, Nat.div_mul_cancel hdiv, hc]
  exact ⟨hm, hdiv, hpow e₁ c₁ he₁ rfl, hpow e₂ c₂ he₂ hm⟩

theorem prop_1_3_part2_rank_classes_proof {g : ℕ} (p : ℕ) (r : Fin g → ℕ) :
    Equivalence (rankRel p r) ∧
      ∀ i j : Fin g, ∀ e₁ e₂ : ℕ,
        r i * p ^ (max e₁ e₂ - e₁) = r j * p ^ (max e₁ e₂ - e₂) → rankRel p r i j := by
  refine ⟨⟨fun _ => ⟨0, 0, rfl⟩, ?_, ?_⟩, fun _ _ e₁ e₂ h =>
    ⟨max e₁ e₂ - e₁, max e₁ e₂ - e₂, h⟩⟩
  · rintro i j ⟨a, b, h⟩
    exact ⟨b, a, h.symm⟩
  · rintro i j k ⟨a, b, hab⟩ ⟨c, d, hcd⟩
    refine ⟨a + c, d + b, ?_⟩
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, hab, ← hcd, mul_right_comm]

theorem prop_1_3_part3_equal_ranks_proof {g : ℕ} (r : Fin g → ℕ) (degT p r₀ : ℕ) (hr₀ : 1 ≤ r₀)
    (hr : ∀ i, r i = r₀) (hdeg : 1 ≤ degT) (hp : 2 ≤ p) :
    (∀ i, cExp r degT i = 1) ∧
      ∀ e₁ e₂ : ℕ, r₀ * p ^ (max e₁ e₂ - e₁) = r₀ * p ^ (max e₁ e₂ - e₂) → e₁ = e₂ := by
  constructor
  · intro i
    have hD : DExp r degT = dExp r degT i := by
      apply Nat.dvd_antisymm
      · apply Finset.lcm_dvd
        intro j _
        simp only [dExp, hr, dvd_refl]
      · exact Finset.dvd_lcm (Finset.mem_univ i)
    rw [cExp, hD, dExp, hr]
    exact Nat.div_self (Nat.mul_pos hr₀ hdeg)
  · intro e₁ e₂ h
    have he := (pow_right_strictMono₀ (show 1 < p from hp)).injective (Nat.mul_left_cancel hr₀ h)
    omega

end BogomolovDrinfeld
