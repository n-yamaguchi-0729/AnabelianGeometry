/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GeometricAbelScalarPoints
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.OpenAbelPlaces

/-! # The ordinary Picard quotient on the original geometric Jacobian points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry.GeneralizedJacobian

variable {k : Type u} [Field k] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))
  (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L]

local notation "cL" => baseChange k c L
local notation "DL" => D.changeBaseOfIdentity (specMap k L)
local notation "F" => Scheme.functionField (pullback c (specMap k L))
local notation "S" => Over.mk (specMap k L)
local notation "J" => CommGrp.X (groupScheme c D)

/-- The geometric model's divisor classes with the actual boundary modulus
identified with points over the original field. -/
def geometricJacobianClassEquiv :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    ((literalCurveModel cL).functionFieldModulus DL).ClassGroupZero ≃+ Additive (S ⟶ J) := by
  intro alg
  have : GeometricallyIntegral (literalCurveModel cL).toBase :=
    inferInstanceAs (GeometricallyIntegral cL)
  exact ((literalCurveModel cL).divisorClassPointEquiv DL).trans
    (geometricScalarJacobianEquiv c D L).toAdditive

/-- The actual ordinary Picard projection, built on extension-field points. -/
def geometricJacobianPic0Projection :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    Additive (S ⟶ J) →+ Pic0 L F := by
  intro alg
  exact ((literalCurveModel cL).functionFieldModulus DL).toPic0.comp
    (geometricJacobianClassEquiv c D L).symm.toAddMonoidHom

/-- This projection is onto, even for nonreduced modulus. -/
theorem geometricJacobianPic0Projection_surjective :
    Function.Surjective (geometricJacobianPic0Projection c D L) := by
  let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
  have : IsCurveOver L F := (literalCurveModel_functionField_properties cL).1
  exact ((literalCurveModel cL).functionFieldModulus DL).toPic0_surjective.comp
    (geometricJacobianClassEquiv c D L).symm.surjective

/-- On the actual geometric Jacobian, the kernel is tested by forgetting
the boundary rigidification on the scalar-extended curve. -/
def geometricJacobianPic0Kernel (z : S ⟶ J) : Prop :=
  let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
  geometricJacobianPic0Projection c D L (Additive.ofMul z) = 0

/-- The projection has the expected value on every geometric divisor class. -/
theorem geometricJacobianPic0Projection_class :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    ∀ z : ((literalCurveModel cL).functionFieldModulus DL).ClassGroupZero,
    geometricJacobianPic0Projection c D L (geometricJacobianClassEquiv c D L z) =
      ((literalCurveModel cL).functionFieldModulus DL).toPic0 z := by
  intro alg z
  exact congrArg ((literalCurveModel cL).functionFieldModulus DL).toPic0
    ((geometricJacobianClassEquiv c D L).symm_apply_apply z)

/-- Exact kernel test after passage to the geometric model. -/
theorem geometricJacobianPic0Kernel_class :
    let _ : Algebra L F := (baseToFunctionField cL).toAlgebra
    ∀ z : ((literalCurveModel cL).functionFieldModulus DL).ClassGroupZero,
    geometricJacobianPic0Kernel c D L (Additive.toMul (geometricJacobianClassEquiv c D L z)) ↔
      ((literalCurveModel cL).functionFieldModulus DL).toPic0 z = 0 := by
  intro alg z
  change geometricJacobianPic0Projection c D L (geometricJacobianClassEquiv c D L z) = 0 ↔ _
  rw [geometricJacobianPic0Projection_class]

end AlgebraicGeometry.GeneralizedJacobian
