/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteExtensionCurve

/-!
# Function-field data with a fixed constant-field algebra

A ray construction uses one rational-function-field presentation together
with its scalar compatibility, finite dimension and principal divisors.
These data are kept together without adding any transfer or reconstruction
assumption. For a finite extension they come from the original rational
parameter of the base field and the proved curve theorem.
-/

@[expose] public section

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- The four original inputs to a ray construction over a fixed field algebra. -/
structure RayFunctionFieldData (k F : Type*) [Field k] [Field F]
    [baseAlgebra : Algebra k F] where
  /-- The chosen rational parameter. -/
  ratFuncAlgebra : Algebra (RatFunc k) F
  /-- Its compatibility with the fixed constant-field algebra. -/
  ratFuncTower : @IsScalarTower k (RatFunc k) F
    Algebra.toSMul ratFuncAlgebra.toSMul baseAlgebra.toSMul
  /-- The field is finite over the chosen rational-function field. -/
  functionField : @_root_.FunctionField k F _ _ ratFuncAlgebra
  /-- The principal divisors over the fixed constants. -/
  principalDivisors : AlgebraicCurve.HasPrincipalDivisors k F

namespace RayFunctionFieldData

/-- Keep an already supplied presentation and its proofs unchanged. -/
def ofInstances (k F : Type*) [Field k] [Field F] [Algebra k F]
    [a : Algebra (RatFunc k) F] [h : IsScalarTower k (RatFunc k) F]
    [hf : _root_.FunctionField k F] [hp : AlgebraicCurve.HasPrincipalDivisors k F] :
    RayFunctionFieldData k F where
  ratFuncAlgebra := a
  ratFuncTower := h
  functionField := hf
  principalDivisors := hp

/-- A finite extension retains the base field's original rational parameter. -/
noncomputable def ofFiniteExtension (k K F : Type*)
    [Field k] [Finite k] [Field K] [Field F]
    [Algebra k K] [Algebra k F] [Algebra K F] [IsScalarTower k K F]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [_root_.FunctionField k K] [FiniteDimensional K F] :
    RayFunctionFieldData k F :=
  let presentation := ClassFieldTheory.FunctionField.finiteExtensionRatFuncAlgebra k K F
  { ratFuncAlgebra := presentation.val
    ratFuncTower := presentation.property.1
    functionField := presentation.property.2
    principalDivisors :=
      (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K F).toHasPrincipalDivisors }

end RayFunctionFieldData

end AnabelianGeometry.FiniteField.ArithmeticSection
