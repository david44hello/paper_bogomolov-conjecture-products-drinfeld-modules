-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Basic

/-!
# Definitions

The objects named in the statements: the equal-degree exponents `d i`, `D`, `c i` of Section 1, the
Tate approximants of the canonical local height of Section 2.1, the essential minimum and generic
sequences of Section 2.3, the rank relation of Proposition 1.3(2), and the torsion and equal-degree
endomorphism `S` of a product of module structures `φ i : A →+* AddMonoid.End M` on `M ^ g`.
-/

@[expose] public section

namespace BogomolovDrinfeld

open Filter Topology Set
open scoped ENNReal

/-! ### Equal-degree exponents (Section 1) -/

/-- `d i = r i * deg t`. -/
def dExp {g : ℕ} (r : Fin g → ℕ) (degT : ℕ) (i : Fin g) : ℕ := r i * degT

/-- `D = lcm (d 1, ..., d g)`. -/
def DExp {g : ℕ} (r : Fin g → ℕ) (degT : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin g)).lcm (dExp r degT)

/-- `c i = D / d i`. -/
def cExp {g : ℕ} (r : Fin g → ℕ) (degT : ℕ) (i : Fin g) : ℕ := DExp r degT / dExp r degT i

/-! ### Canonical local heights (Section 2.1) -/

/-- The base-`b` positive logarithm `log⁺_b u = max 0 (log_b u)`. -/
noncomputable def logPlus (b u : ℝ) : ℝ := max 0 (Real.logb b u)

/-- The `n`-th Tate approximant `log⁺_b |f^n(x)|_v / Q^n` of the canonical local height of an
additive map `f` at an absolute value `v`. -/
noncomputable def tateApprox {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (f : L →+ L)
    (b Q : ℝ) (n : ℕ) (x : L) : ℝ :=
  logPlus b (v ((⇑f)^[n] x)) / Q ^ n

/-! ### Essential minimum and generic sequences (Theorem 1.1, Section 2.3) -/

/-- The essential minimum `sup_{Z ⊊ Y closed} inf_{P ∈ Y \ Z} h P` of a height `h` on a space `Y`,
valued in `[0, ∞]`. -/
noncomputable def essMin {Y : Type*} [TopologicalSpace Y] (h : Y → ℝ) : ℝ≥0∞ :=
  ⨆ (Z : Set Y) (_ : IsClosed Z) (_ : Z ≠ Set.univ),
    ⨅ (P : Y) (_ : P ∉ Z), ENNReal.ofReal (h P)

/-- A sequence is generic if every proper closed subset contains only finitely many of its terms. -/
def IsGenericSeq {Y : Type*} [TopologicalSpace Y] (P : ℕ → Y) : Prop :=
  ∀ Z : Set Y, IsClosed Z → Z ≠ Set.univ → {n | P n ∈ Z}.Finite

/-! ### Rank classes (Proposition 1.3(2)) -/

/-- `i ~ j` iff `r i / r j ∈ p ^ ℤ`, written without division: `r i * p ^ a = r j * p ^ b`. -/
def rankRel {g : ℕ} (p : ℕ) (r : Fin g → ℕ) (i j : Fin g) : Prop :=
  ∃ a b : ℕ, r i * p ^ a = r j * p ^ b

/-! ### Products of module structures (Sections 1 and 5) -/

/-- The torsion `Φ[tors] = ∏ i, ⋃_{a ≠ 0} ker (φ i a)` of a product of module structures. -/
def prodTors {A M : Type*} [CommRing A] [AddCommGroup M] {g : ℕ}
    (φ : Fin g → A →+* AddMonoid.End M) : Set (Fin g → M) :=
  {x | ∀ i, ∃ a : A, a ≠ 0 ∧ φ i a (x i) = 0}

/-- The equal-degree endomorphism `S = (φ 1 (t ^ c 1), ..., φ g (t ^ c g))` of `M ^ g`. -/
def Sendo {A M : Type*} [CommRing A] [AddCommGroup M] {g : ℕ}
    (φ : Fin g → A →+* AddMonoid.End M) (t : A) (c : Fin g → ℕ) :
    (Fin g → M) →+ (Fin g → M) where
  toFun x i := φ i (t ^ c i) (x i)
  map_zero' := by
    funext i
    simp
  map_add' x y := by
    funext i
    simp

end BogomolovDrinfeld
