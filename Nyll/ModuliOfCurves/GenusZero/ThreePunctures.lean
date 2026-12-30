/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.GenusZero.ProjectiveChart
public import Nyll.ModuliOfCurves.GenusZero.ForgetFiber
import Mathlib.Tactic.FinCases

/-!
# The three-punctured line in the actual projective model

This comparison identifies the normalized parameter scheme with the
punctured Proj used in the arithmetic and geometric fundamental groups.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace
open ArithmeticProjectiveLine AnabelianGeometry.ProjectiveLine Configuration

universe u

variable (K : Type u) [Field K]

attribute [local instance] MvPolynomial.gradedAlgebra

theorem triple_boundary [DecidableEq (Projectivization K (K × K))] :
    boundary (triple K) = {infinityPoint, affinePoint 0, affinePoint 1} := by
  ext p
  rw [mem_boundary, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    cases i with
    | inr i => exact Fin.elim0 i
    | inl i =>
      fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨.inl 1, rfl⟩
    · exact ⟨.inl 0, rfl⟩
    · exact ⟨.inl 2, rfl⟩

theorem infinity_puncture :
    projectivePunctureOpen (infinityPoint (K := K)) = infinityComplement K := by
  rw [infinityPoint, projectivePunctureOpen_mk]
  simp only [punctureForm, map_zero, zero_mul, map_one, one_mul, zero_sub]
  ext x
  let I : Ideal (MvPolynomial (Fin 2) K) := x.asHomogeneousIdeal.toIdeal
  change -MvPolynomial.X 1 ∉ I ↔ MvPolynomial.X 1 ∉ I
  exact not_congr I.neg_mem_iff

theorem threePunctured_eq : threePunctured K = frameComplement K := by
  classical
  rw [threePunctured, rationalConfigurationOpen, triple_boundary, Finset.inf_insert,
    Finset.inf_insert, Finset.inf_singleton, infinity_puncture]
  rfl

/-- The punctured scheme used for the geometric group, over its original field. -/
abbrev tripleFiber : Over (Spec (.of K)) := openPart (line K) (threePunctured K)

/-- Identify the normalized scheme with the actual three-punctured line over the field. -/
def normalizedTripleIso : normalized (Spec (.of K)) (Fin 1) ≅ tripleFiber K := by
  unfold tripleFiber
  rw [threePunctured_eq]
  exact projectiveChartIso K

end Nyll.ModuliOfCurves.GenusZero
