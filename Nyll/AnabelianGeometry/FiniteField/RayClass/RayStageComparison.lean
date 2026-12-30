/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayData

/-!
# Ray maps over fixed stage presentations

The same stored dictionaries define the quotient map and all parts of a
comparison. Concrete comparison constructors must supply the degree and
local-closure proofs; no transfer or conjugation claim is stored here.
-/

@[expose] public section

open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

/-- The original absolute-abelian group of the stored field. -/
abbrev Absolute {k : Type*} [Field k] (stage : Data k) : Type _ :=
  letI := stage.field
  localAbsoluteAbelianProfinite stage.carrier

/-- The places of a stage with its stored field and constant action. -/
abbrev Places {k : Type*} [Field k] (stage : Data k) : Type _ :=
  letI := stage.field
  letI := stage.baseAlgebra
  Place k stage.carrier

/-- The actual quotient map for a fixed native stage. -/
noncomputable def quotient {k : Type*} [Field k] [Finite k] (stage : Data k) :
    Absolute stage →* RayGroup stage :=
  letI := stage.field
  letI := stage.baseAlgebra
  letI := stage.presentation.ratFuncAlgebra
  letI := stage.presentation.ratFuncTower
  letI := stage.presentation.functionField
  letI := stage.presentation.principalDivisors
  QuotientGroup.mk' (artinRaySubgroup stage.modulus)

/-- Degree compatibility with both stored presentations fixed. -/
def Degree {k : Type*} [Field k] [Finite k] (source target : Data k)
    (ray : RayGroup source ≃* RayGroup target) : Prop :=
  letI := source.field
  letI := source.baseAlgebra
  letI := source.presentation.ratFuncAlgebra
  letI := source.presentation.ratFuncTower
  letI := source.presentation.functionField
  letI := source.presentation.principalDivisors
  letI := target.field
  letI := target.baseAlgebra
  letI := target.presentation.ratFuncAlgebra
  letI := target.presentation.ratFuncTower
  letI := target.presentation.functionField
  letI := target.presentation.principalDivisors
  ∀ g, rayAbelianDegree target.modulus (ray g) = rayAbelianDegree source.modulus g

/-- The local Artin closure assertion over two ordinary fields and fixed presentations. -/
def LocalClosureOfFields
    {k F₁ F₂ : Type*} [Field k] [Finite k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
    [FunctionField k F₁] [HasPrincipalDivisors k F₁]
    [Algebra k F₂] [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
    [FunctionField k F₂] [HasPrincipalDivisors k F₂]
    (sourceModulus : FunctionField.RayClass.Modulus k F₁)
    (targetModulus : FunctionField.RayClass.Modulus k F₂)
    (ray : (localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup sourceModulus) ≃*
      (localAbsoluteAbelianProfinite F₂ ⧸ artinRaySubgroup targetModulus))
    (places : Place k F₁ ≃ Place k F₂) : Prop :=
  ∀ w g,
    g ∈ (localRayAbsoluteArtin sourceModulus w).range.topologicalClosure ↔
      ray g ∈ (localRayAbsoluteArtin targetModulus (places w)).range.topologicalClosure

/-- Local Artin closure compatibility with both stored presentations fixed. -/
def LocalClosure {k : Type*} [Field k] [Finite k] (source target : Data k)
    (ray : RayGroup source ≃* RayGroup target) (places : Places source ≃ Places target) : Prop :=
  letI := source.field
  letI := source.baseAlgebra
  letI := source.presentation.ratFuncAlgebra
  letI := source.presentation.ratFuncTower
  letI := source.presentation.functionField
  letI := source.presentation.principalDivisors
  letI := target.field
  letI := target.baseAlgebra
  letI := target.presentation.ratFuncAlgebra
  letI := target.presentation.ratFuncTower
  letI := target.presentation.functionField
  letI := target.presentation.principalDivisors
  LocalClosureOfFields source.modulus target.modulus ray places

/-- A ray and place comparison together with its proved degree and local data. -/
structure Comparison {k : Type*} [Field k] [Finite k] (source target : Data k) where
  /-- The actual ray-group isomorphism. -/
  ray : RayGroup source ≃* RayGroup target
  /-- The actual place correspondence. -/
  places : Places source ≃ Places target
  /-- The degree is retained by the ray map. -/
  degree : Degree source target ray
  /-- The ray map retains the local Artin closures at corresponding places. -/
  localClosure : LocalClosure source target ray places

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
