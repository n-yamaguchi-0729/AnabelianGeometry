/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

/-! # Comparing the terms of the Riemann–Roch formula

The first family tests a relation on a divisor and its expected Euler
characteristic. The second also supplies the dimension for the residual
divisor, using each nonzero differential as a canonical representative.
-/

@[expose] public section

namespace AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- Test a relation against the Euler characteristic of each divisor. -/
abbrev divisorEulerRelation (R : Divisor K F → ℤ → Prop) : Prop :=
  ∀ [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)] (D : Divisor K F),
    R D (D.degree + 1 - genus K F)

/-- The Euler characteristic bounds the dimension of sections from below. -/
def RiemannInequality : Prop :=
  divisorEulerRelation K F fun D χ => χ ≤ (ell D : ℤ)

/-- Speciality as the difference between dimension and Euler characteristic. -/
def RiemannIndexFormula : Prop :=
  divisorEulerRelation K F fun D χ => (indexOfSpecialty D : ℤ) = ell D - χ

/-- Test a relation involving the dimension of the complementary linear system. -/
abbrev canonicalEulerRelation (R : Divisor K F → ℤ → ℤ → Prop) : Prop :=
  ∀ [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K F, v.DCoordGenerates] {ω : KaehlerDifferential K F} (nz : ω ≠ 0)
    (D : Divisor K F), R D (D.degree + 1 - genus K F) (ell (canonicalDivisorOf nz - D))

/-- Adelic speciality equals the dimension of the complementary system. -/
def WeilDualityAdelic : Prop :=
  canonicalEulerRelation K F fun D _ r => (indexOfSpecialty D : ℤ) = r

/-- Duality in terms of the Euler characteristic. -/
def WeilDuality : Prop :=
  canonicalEulerRelation K F fun D χ r => (ell D : ℤ) - χ = r

/-- Dimension of the differential space in terms of a canonical divisor. -/
def WeilOmegaEllAgrees : Prop :=
  canonicalEulerRelation K F fun D _ r => (Module.finrank K (omegaSpace D) : ℤ) = r

/-- Riemann–Roch for divisors of the function field. -/
def FunctionFieldRiemannRoch : Prop :=
  canonicalEulerRelation K F fun D χ r => (ell D : ℤ) - r = χ

theorem weilOmegaEllAgrees_iff : WeilOmegaEllAgrees K F ↔ WeilDualityAdelic K F := by
  constructor <;> intro agrees _ _ _ ω nz D
  · exact (congrArg (fun n : ℕ => (n : ℤ)) (finrank_omegaSpace_eq_indexOfSpecialty D)).symm.trans
      (agrees nz D)
  · exact (congrArg (fun n : ℕ => (n : ℤ)) (finrank_omegaSpace_eq_indexOfSpecialty D)).trans
      (agrees nz D)

theorem functionFieldRiemannRoch_of_riemann_and_duality
    (hWD : WeilDuality K F) : FunctionFieldRiemannRoch K F := by
  intro _ _ _ ω nz D
  rw [← hWD nz D, sub_sub_cancel]

theorem weilDuality_of_riemannIndex_of_adelic
    (hRI : RiemannIndexFormula K F) (hWD : WeilDualityAdelic K F) :
    WeilDuality K F := by
  intro _ _ _ ω nz D
  exact (hRI D).symm.trans (hWD nz D)

end AlgebraicCurve
