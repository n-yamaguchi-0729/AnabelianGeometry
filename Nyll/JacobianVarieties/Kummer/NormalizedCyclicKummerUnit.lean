/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.JacobianVarieties.Kummer.OpenDivisorResidues
public import Nyll.AlgebraicCurves.Models.Rational.ProjectiveLineStandardPlace
public import Mathlib.Tactic.NormNum

/-!
# The original normalized coordinate as a Kummer unit

When zero and infinity belong to the boundary, the literal rational coordinate X supplies
the cyclic-cover Kummer unit at every positive exponent. Its actual boundary residues are 1
at zero, -1 at infinity and zero at every other cusp.
-/

@[expose] public section
noncomputable section
attribute [local instance] Classical.propDecidable

open AlgebraicCurve
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

variable {k : Type} [Field k]

/-- The literal normalized coordinate supplies the original Kummer unit. -/
def normalizedCyclicKummerUnit (n : ℕ+) (S : Set (Place k (RatFunc k)))
    (hzero : RationalFunctionField.placeOfPoint k 0 ∈ S)
    (hinfty : RationalFunctionField.placeInfty k ∈ S) :
    Pic0.openKummerUnits k (RatFunc k) S n := by
  classical
  refine ⟨Units.mk0 RatFunc.X RatFunc.X_ne_zero, ?_⟩
  intro V hV
  have h0 : V ≠ RationalFunctionField.placeOfPoint k 0 := fun h => hV (h.symm ▸ hzero)
  have hI : V ≠ RationalFunctionField.placeInfty k := fun h => hV (h.symm ▸ hinfty)
  change (n : ℤ) ∣ V.ord (RatFunc.X : RatFunc k)
  have hX0 : algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - Polynomial.C 0) =
      RatFunc.X := by rw [Polynomial.C_0, sub_zero, RatFunc.algebraMap_X]
  rw [← hX0, RationalFunctionField.ord_X_sub_C, add_apply,
    Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne hI, add_zero]
  exact dvd_zero _

/-- The supplied unit is the original coordinate, before any residue or cohomology quotient. -/
@[simp] theorem normalizedCyclicKummerUnit_val (n : ℕ+)
    (S : Set (Place k (RatFunc k)))
    (hzero : RationalFunctionField.placeOfPoint k 0 ∈ S)
    (hinfty : RationalFunctionField.placeInfty k ∈ S) :
    ((normalizedCyclicKummerUnit n S hzero hinfty).val : RatFunc k) = RatFunc.X := rfl

/-- The literal cyclic coordinate has exactly the two prescribed inertia residues. -/
theorem normalizedCyclicKummerUnit_residue (n : ℕ+)
    (S : Set (Place k (RatFunc k)))
    (hzero : RationalFunctionField.placeOfPoint k 0 ∈ S)
    (hinfty : RationalFunctionField.placeInfty k ∈ S) (V : S) :
    (Pic0.openKummerResidue S n
      (normalizedCyclicKummerUnit n S hzero hinfty)).toAdd V =
      (if V.val = RationalFunctionField.placeOfPoint k 0 then 1 else 0) -
        (if V.val = RationalFunctionField.placeInfty k then 1 else 0) := by
  classical
  change (V.val.ord (RatFunc.X : RatFunc k) : ZMod (n : ℕ)) = _
  have hX0 : algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - Polynomial.C 0) =
      RatFunc.X := by rw [Polynomial.C_0, sub_zero, RatFunc.algebraMap_X]
  rw [← hX0, RationalFunctionField.ord_X_sub_C, add_apply]
  simp only [Finsupp.single_apply, eq_comm]
  split_ifs <;> norm_num

end AnabelianGeometry.KummerTheory
