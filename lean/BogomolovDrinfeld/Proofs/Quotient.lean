-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Set.Finite.Basic

/-!
# A torsion representative from a height bound on the quotient

A height growing by a factor greater than one vanishes on every
preperiodic point. On the quotient, the images of arbitrarily small
representatives give a bound uniform in the number of forward iterates.
A repeated quotient value lifts to a preperiodic representative.
-/

public section

open Function Filter Topology Set

namespace BogomolovDrinfeld

variable {G W : Type*} [AddCommGroup G] [AddCommGroup W]
    {S : G →+ G} {F : W →+ W} {ρ : G →+ W} {h : G → ℝ} {q : ℝ}

theorem height_iterate (scale : ∀ z, h (S z) = q * h z) (n : ℕ) (x : G) :
    h (S^[n] x) = q ^ n * h x := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', scale, ih, pow_succ', mul_assoc]

theorem zero_of_repeat (hq : 1 < q) (scale : ∀ z, h (S z) = q * h z)
    {x : G} {a b : ℕ} (hba : b < a) (hrep : S^[b] x = S^[a] x) : h x = 0 := by
  have heq := congrArg h hrep
  rw [height_iterate scale, height_iterate scale] at heq
  by_contra hn
  exact (pow_lt_pow_right₀ hq hba).ne (mul_right_cancel₀ hn heq)

/-- The correction term lies in the kernel of the quotient, so the
preperiodic representative has the original quotient value. -/
theorem lift_quotient_repeat
    (comm : Semiconj ρ S F) {a b : ℕ} {x : G}
    (onto : SurjOn (fun y => S^[a] y - S^[b] y) ρ.ker ρ.ker)
    (rep : F^[b] (ρ x) = F^[a] (ρ x)) :
    ∃ y ∈ ρ.ker, S^[b] (x - y) = S^[a] (x - y) := by
  have hker : S^[a] x - S^[b] x ∈ ρ.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, comm.iterate_right a x, comm.iterate_right b x,
      rep, sub_self]
  obtain ⟨y, hy, he⟩ := onto hker
  refine ⟨y, hy, ?_⟩
  rw [iterate_map_sub, iterate_map_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp he.symm).symm

/-- A polynomial height comparison on the quotient, combined with a
sequence tending to height zero in the original fibre, uniformly bounds
the forward orbit by the additive constant in that comparison. -/
theorem quotient_orbit_bound
    {w : W → ℝ} {D C : ℝ} {x : G} {u : ℕ → G}
    (comm : Semiconj ρ S F) (scale : ∀ z, h (S z) = q * h z)
    (comparison : ∀ z, w (ρ z) ≤ D * h z + C)
    (fibre : ∀ n, ρ (u n) = ρ x) (small : Tendsto (fun n => h (u n)) atTop (𝓝 0))
    (k : ℕ) : w (F^[k] (ρ x)) ≤ C := by
  have hlim : Tendsto (fun n => D * (q ^ k * h (u n)) + C) atTop (𝓝 C) := by
    simpa only [mul_zero, zero_add] using ((small.const_mul (q ^ k)).const_mul D).add_const C
  apply ge_of_tendsto' hlim
  intro n
  have hin := comparison (S^[k] (u n))
  rw [comm.iterate_right k, fibre, height_iterate scale] at hin
  exact hin

/-- The torsion translate deduction. The rational locus is taken over a
fixed finite extension containing the quotient point and preserved by the
induced map. The height comparison absorbs the bounded error between the
Weil height and the canonical height. -/
theorem torsionRepresentative
    {w : W → ℝ} {D C : ℝ} {x : G} {u : ℕ → G} {T : Set G} {K : Set W}
    (comm : Semiconj ρ S F) (hq : 1 < q) (scale : ∀ z, h (S z) = q * h z)
    (heightZero : ∀ z, h z = 0 → z ∈ T)
    (comparison : ∀ z, w (ρ z) ≤ D * h z + C)
    (rational : ρ x ∈ K) (definedOver : MapsTo F K K)
    (northcott : ∀ B : ℝ, {z ∈ K | w z ≤ B}.Finite)
    (onto : ∀ a b : ℕ, b < a → SurjOn (fun y => S^[a] y - S^[b] y) ρ.ker ρ.ker)
    (fibre : ∀ n, ρ (u n) = ρ x) (small : Tendsto (fun n => h (u n)) atTop (𝓝 0)) :
    ∃ ζ ∈ T, ∃ y ∈ ρ.ker, x = ζ + y := by
  have hmaps : MapsTo (fun k : ℕ => F^[k] (ρ x)) univ {z ∈ K | w z ≤ C} :=
    fun k _ => ⟨definedOver.iterate k rational,
      quotient_orbit_bound comm scale comparison fibre small k⟩
  obtain ⟨b, _, a, _, hba, rep⟩ := infinite_univ.exists_lt_map_eq_of_mapsTo hmaps (northcott C)
  obtain ⟨y, hy, he⟩ := lift_quotient_repeat comm (onto a b hba) rep
  exact ⟨x - y, heightZero _ (zero_of_repeat hq scale hba he), y, hy, (sub_add_cancel x y).symm⟩

/-! ## Torsion density on the stable subgroup

Here the source group is the stable subgroup itself and the quotient is
by the identity component of the closure of its torsion. We replace the
degree count by bijectivity on the finite union of all iterated kernels.
-/

/-- Lift a point of an iterated quotient kernel, correcting its lift by
an element of the original quotient kernel. -/
theorem lift_iterated_kernel (comm : Semiconj ρ S F)
    (proj : Surjective ρ) (onto : SurjOn S ρ.ker ρ.ker)
    {z : W} {n : ℕ} (hz : F^[n] z = 0) :
    ∃ y, S^[n] y = 0 ∧ ρ y = z := by
  obtain ⟨x, rfl⟩ := proj z
  have hk : S^[n] x ∈ ρ.ker := (comm.iterate_right n x).trans hz
  obtain ⟨y, hy, he⟩ := onto.iterate n hk
  refine ⟨x - y, ?_, ?_⟩
  · rw [iterate_map_sub, he, sub_self]
  · rw [map_sub, AddMonoidHom.mem_ker.mp hy, sub_zero]

/-- A surjective endomorphism with finite union of iterated kernels is
injective, since it permutes that union. -/
theorem injective_of_finite_kernels (hf : Surjective F)
    (hfin : {z : W | ∃ n : ℕ, F^[n] z = 0}.Finite) : Injective F := by
  let U := {z : W | ∃ n : ℕ, F^[n] z = 0}
  have hm : MapsTo F U U := by
    rintro z ⟨n, hn⟩
    exact ⟨n, by rw [← iterate_succ_apply, iterate_succ_apply', hn, map_zero]⟩
  have hs : SurjOn F U U := by
    rintro z ⟨n, hn⟩
    obtain ⟨y, rfl⟩ := hf z
    exact ⟨y, ⟨n + 1, by rw [iterate_succ_apply, hn]⟩, rfl⟩
  have hi := ((hfin.surjOn_iff_bijOn_of_mapsTo hm).mp hs).2.1
  exact (injective_iff_map_eq_zero F).mpr fun z hz =>
    hi (show z ∈ U from ⟨1, hz⟩) (show (0 : W) ∈ U from ⟨0, rfl⟩) (hz.trans (map_zero F).symm)

/-- The finite component group bounds the union of the quotient kernels. -/
theorem quotient_injective {T : Set G}
    (comm : Semiconj ρ S F) (proj : Surjective ρ) (surj : Surjective S)
    (onto : SurjOn S ρ.ker ρ.ker) (components : (ρ '' T).Finite)
    (hq : 1 < q) (scale : ∀ z, h (S z) = q * h z) (heightZero : ∀ z, h z = 0 → z ∈ T) :
    Injective F := by
  apply injective_of_finite_kernels
  · intro z
    obtain ⟨x, rfl⟩ := proj z
    obtain ⟨y, rfl⟩ := surj x
    exact ⟨ρ y, (comm y).symm⟩
  · apply components.subset
    rintro z ⟨n, hn⟩
    obtain ⟨y, hy, he⟩ := lift_iterated_kernel comm proj onto hn
    have hr : S^[n] y = S^[n + 1] y := by rw [iterate_succ_apply', hy, map_zero]
    exact ⟨y, heightZero y (zero_of_repeat hq scale n.lt_succ_self hr), he⟩

/-- Project arbitrary preimages of a point. The inverse images on the
quotient are rational and bounded, so two coincide by Northcott finiteness. -/
theorem backward_quotient_repeat
    {w : W → ℝ} {D C : ℝ} {K : Set W} {x : G}
    (comm : Semiconj ρ S F) (surj : Surjective S) (hq : 1 < q)
    (scale : ∀ z, h (S z) = q * h z) (nonneg : ∀ z, 0 ≤ h z) (hD : 0 ≤ D)
    (comparison : ∀ z, w (ρ z) ≤ D * h z + C)
    (rational : ρ x ∈ K) (inv : ∀ z, F z ∈ K → z ∈ K)
    (northcott : ∀ B : ℝ, {z ∈ K | w z ≤ B}.Finite) :
    ∃ k : ℕ, 0 < k ∧ F^[k] (ρ x) = ρ x := by
  choose u hu using fun n : ℕ => surj.iterate n x
  have back (n : ℕ) : F^[n] (ρ (u n)) = ρ x :=
    (comm.iterate_right n (u n)).symm.trans (congrArg ρ (hu n))
  have rat (n : ℕ) (z : W) (hz : F^[n] z ∈ K) : z ∈ K := by
    induction n with
    | zero => exact hz
    | succ n ih => exact ih (inv _ (by rwa [iterate_succ_apply'] at hz))
  have bounds (n : ℕ) : h (u n) ≤ h x := calc
    h (u n) ≤ q ^ n * h (u n) := le_mul_of_one_le_left (nonneg _) (one_le_pow₀ hq.le)
    _ = h x := by rw [← height_iterate scale, hu]
  have hm : MapsTo (fun n => ρ (u n)) univ {z ∈ K | w z ≤ D * h x + C} :=
    fun n _ => ⟨rat n _ ((back n).symm ▸ rational),
      (comparison _).trans (add_le_add (mul_le_mul_of_nonneg_left (bounds n) hD) le_rfl)⟩
  obtain ⟨b, _, a, _, hba, he⟩ := infinite_univ.exists_lt_map_eq_of_mapsTo hm (northcott _)
  refine ⟨a - b, Nat.sub_pos_of_lt hba, ?_⟩
  calc
    F^[a - b] (ρ x) = F^[a - b] (F^[b] (ρ (u b))) := congrArg _ (back b).symm
    _ = ρ x := by rw [he, ← iterate_add_apply, Nat.sub_add_cancel hba.le, back]

/-- Density of torsion, conditional on the algebraic facts about the
quotient by the connected component of the torsion closure. In particular,
the inverse of an injective induced map must preserve rationality over a
suitable finite extension, as for a separable isogeny of degree one. -/
theorem torsionDense [TopologicalSpace G] {T : AddSubgroup G}
    {w : W → ℝ} {D C : ℝ}
    (trans : ∀ z : G, Continuous fun u => z + u)
    (comm : Semiconj ρ S F) (proj : Surjective ρ) (surj : Surjective S)
    (onto : SurjOn S ρ.ker ρ.ker)
    (ontoDiff : ∀ k : ℕ, 0 < k → SurjOn (fun y => S^[k] y - y) ρ.ker ρ.ker)
    (components : (ρ '' (T : Set G)).Finite)
    (kerSub : (ρ.ker : Set G) ⊆ closure (T : Set G))
    (hq : 1 < q) (scale : ∀ z, h (S z) = q * h z) (nonneg : ∀ z, 0 ≤ h z)
    (heightZero : ∀ z, h z = 0 → z ∈ T)
    (hD : 0 ≤ D) (comparison : ∀ z, w (ρ z) ≤ D * h z + C)
    (rationalInverse : Injective F → ∀ v : W, ∃ K : Set W, v ∈ K ∧
      (∀ z, F z ∈ K → z ∈ K) ∧ (∀ B : ℝ, {z ∈ K | w z ≤ B}.Finite)) :
    Dense (T : Set G) := by
  have inj := quotient_injective comm proj surj onto components hq scale heightZero
  intro x
  obtain ⟨K, hx, inv, north⟩ := rationalInverse inj (ρ x)
  obtain ⟨k, hk, rep⟩ := backward_quotient_repeat comm surj hq scale nonneg hD comparison hx inv north
  obtain ⟨y, hy, he⟩ := lift_quotient_repeat (b := 0) (a := k) (x := x)
    comm (ontoDiff k hk) rep.symm
  have hxy := heightZero (x - y) (zero_of_repeat hq scale hk he)
  have hm : MapsTo (fun u => x - y + u) (T : Set G) (T : Set G) :=
    fun _ hu => T.add_mem hxy hu
  have hz : x - y + y ∈ closure (T : Set G) := hm.closure (trans _) (kerSub hy)
  rwa [sub_add_cancel] at hz

theorem prop_5_2_proof {G W : Type*} [AddCommGroup G] [AddCommGroup W] [TopologicalSpace G]
    (S : G →+ G) (F : W →+ W) (ρ : G →+ W) (h : G → ℝ) (q : ℝ) (T : AddSubgroup G)
    (w : W → ℝ) (D C : ℝ) (trans : ∀ z : G, Continuous fun u => z + u)
    (comm : Function.Semiconj ρ S F) (proj : Function.Surjective ρ)
    (surj : Function.Surjective S) (onto : Set.SurjOn S (ρ.ker : Set G) (ρ.ker : Set G))
    (ontoDiff : ∀ k : ℕ, 0 < k →
      Set.SurjOn (fun y => (⇑S)^[k] y - y) (ρ.ker : Set G) (ρ.ker : Set G))
    (components : (ρ '' (T : Set G)).Finite)
    (kerSub : (ρ.ker : Set G) ⊆ closure (T : Set G))
    (hq : 1 < q) (scale : ∀ z, h (S z) = q * h z) (nonneg : ∀ z, 0 ≤ h z)
    (heightZero : ∀ z, h z = 0 → z ∈ T) (hD : 0 ≤ D) (comparison : ∀ z, w (ρ z) ≤ D * h z + C)
    (rationalInverse : Function.Injective F → ∀ v : W, ∃ K : Set W, v ∈ K ∧
      (∀ z, F z ∈ K → z ∈ K) ∧ (∀ B : ℝ, {z ∈ K | w z ≤ B}.Finite)) :
    Dense (T : Set G) := by
  exact torsionDense trans comm proj surj onto ontoDiff components kerSub hq scale nonneg
    heightZero hD comparison rationalInverse

end BogomolovDrinfeld
