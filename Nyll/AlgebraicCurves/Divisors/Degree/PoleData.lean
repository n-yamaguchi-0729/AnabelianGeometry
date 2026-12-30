/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.PNat.Basic
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic

/-! # Sections with a common pole bound -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

/-- A coordinate and independent columns of sections. The pole bound and
its degree are retained even if the bound is larger than the polar divisor. -/
structure PoleDivisorPackage (K F : Type*) [Field K] [Field F] [Algebra K F] where
  /-- Effective bound on the poles. -/
  bound : {D : Divisor K F // 0 ≤ D}
  /-- Positive degree of the bound. -/
  degree : ℕ+
  /-- Agreement with the divisor degree. -/
  degree_spec : bound.val.degree = (degree.val : ℤ)
  /-- Function with poles bounded by the divisor. -/
  coordinate : LSpace bound.val
  /-- Common multiplier for the column bound. -/
  c : ℕ
  /-- Functions used as columns. -/
  columns : Fin degree.val → LSpace (c • bound.val)
  /-- Independence of all coordinate powers times the columns. -/
  independent : LinearIndependent K (fun i : ℕ × Fin degree.val =>
    (coordinate : F) ^ i.1 * (columns i.2 : F))

/-- Existence of a pole divisor package. -/
abbrev HasPoleDivisorPackage (K F : Type*) [Field K] [Field F] [Algebra K F] :=
  Nonempty (PoleDivisorPackage K F)

variable {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K F]

namespace PoleDivisorPackage

variable (P : PoleDivisorPackage K F)

/-- Underlying effective divisor. -/
abbrev B := P.bound.val
/-- Number of columns. -/
abbrev n := P.degree.val
/-- Coordinate as a field element. -/
abbrev x := P.coordinate.val
/-- Column as a field element. -/
abbrev u (i : Fin P.n) := (P.columns i).val

theorem hB_eff : 0 ≤ P.B := P.bound.property
theorem hn_pos : 0 < P.n := P.degree.property
theorem degB_eq : P.B.degree = (P.n : ℤ) := P.degree_spec
theorem hx_mem : P.x ∈ LSpace P.B := P.coordinate.property
theorem hu_mem (i : Fin P.n) : P.u i ∈ LSpace (P.c • P.B) := (P.columns i).property
theorem lin_indep : LinearIndependent K (fun i : ℕ × Fin P.n => P.x ^ i.1 * P.u i.2) :=
  P.independent

end PoleDivisorPackage

/-- The coordinate is a section of a rational point, with a genuine pole there. -/
structure TranscendenceTower (K E F : Type*) [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F] where
  /-- Distinguished place of degree one. -/
  point : {P : Place K E // P.deg = 1}
  /-- Coordinate regular away from the distinguished point. -/
  coordinate : LSpace (Finsupp.single point.val (1 : ℤ))
  /-- The coordinate has a simple pole there. -/
  simple : point.val.ord coordinate.val = -1

variable [Algebra K E] [Algebra E F] [IsScalarTower K E F]

namespace TranscendenceTower

variable (T : TranscendenceTower K E F)

/-- Distinguished place of the tower. -/
abbrev v := T.point.val
/-- Coordinate in the intermediate field. -/
abbrev x := T.coordinate.val
/-- Coordinate in the extension field. -/
abbrev xF := algebraMap E F T.x

theorem hvdeg : T.v.deg = 1 := T.point.property
theorem hxv : T.v.ord T.x = -1 := T.simple

theorem hx_indep : LinearIndependent K (fun i : ℕ => T.x ^ i) :=
  linearIndependent_pow_of_transcendental
    (T.v.transcendental_of_ord_ne_zero (by rw [T.hxv]; decide))

theorem hxreg (P : Place K E) (away : P ≠ T.v) : 0 ≤ P.ord T.x := by
  rcases mem_lSpace_iff_ord.mp T.coordinate.property with z | orders
  · rw [show T.x = 0 from z, P.ord_zero]
  · simpa only [Finsupp.single_eq_of_ne (show P ≠ T.point.val from away), neg_zero] using! orders P

/-- Pole divisor of the lifted coordinate. -/
def poleDivisor [Algebra.IsSeparable E F] [HasPrincipalDivisors K F] : Divisor K F :=
  Divisor.pullback F (Finsupp.single T.point.val 1)

/-- Regularity outside the distinguished place. -/
def RegularOutside (A : Type*) [CommRing A] [Algebra A E] (T : TranscendenceTower K E F) :=
  ∀ P : Place K E, P ≠ T.v → ∀ a : A, algebraMap A E a ∈ P.toValuationSubring

end TranscendenceTower

/-- Sections in the top field must be independent over the intermediate
field, even though the pole filtration itself is defined over the base. -/
structure IntegralBasisInLSpace [Algebra.IsSeparable E F] [HasPrincipalDivisors K F]
    (T : TranscendenceTower K E F) where
  /-- Multiplier bounding the basis sections. -/
  c : ℕ
  /-- Basis candidates with the common pole bound. -/
  sections : Fin (Module.finrank E F) → LSpace (c • T.poleDivisor)
  /-- Linear independence over the intermediate field. -/
  independent : LinearIndependent E (fun i => (sections i : F))

namespace IntegralBasisInLSpace

variable [Algebra.IsSeparable E F] [HasPrincipalDivisors K F] {T : TranscendenceTower K E F}
  (U : IntegralBasisInLSpace T)

/-- Underlying basis element. -/
abbrev u (i : Fin (Module.finrank E F)) := (U.sections i).val
theorem hu_mem (i) : U.u i ∈ LSpace (U.c • T.poleDivisor) := (U.sections i).property
theorem hu_indep : LinearIndependent E U.u := U.independent

end IntegralBasisInLSpace

variable (K E F)

/-- Existence of a basis with bounded poles. -/
abbrev HasIntegralBasisInLSpace [Algebra.IsSeparable E F] [HasPrincipalDivisors K F]
    (T : TranscendenceTower K E F) := Nonempty (IntegralBasisInLSpace T)

/-- Existence of a basis regular away from the chosen poles. -/
def HasIntegralBasisRegularOutside [Algebra.IsSeparable E F] (T : TranscendenceTower K E F) :=
  ∃ u : Fin (Module.finrank E F) →
    {x : F // ∀ P : Place K F, P.restrict E ≠ T.v → 0 ≤ P.ord x},
    LinearIndependent E (fun i => (u i).val)

/-- Existence of a subring of regular fractions. -/
def HasRegularFractionSubring (T : TranscendenceTower K E F) :=
  ∃ A : Subalgebra K E, IsFractionRing A E ∧ T.RegularOutside A

end AlgebraicCurve

end
