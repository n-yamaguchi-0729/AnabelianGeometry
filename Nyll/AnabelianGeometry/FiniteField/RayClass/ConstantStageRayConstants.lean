/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayData

/-!
# The actual enlarged constants of a fixed native stage

The selected constant-cover construction supplies the constant action on
the fixed native carrier. Its scalar compatibility is the proved original
pullback compatibility, rather than an additional hypothesis.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField FunctionField.RayClass

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

attribute [local instance] Data.field Data.baseAlgebra
  GeometricallyIrreducible.geometricallyConnected
  constantStageBoundary_openGeometricallyIntegral

/-- The enlarged constants, with their original action on one fixed stage. -/
structure Constants {k : Type*} [Field k] (stage : Data k) where
  /-- The actual finite constant field. -/
  carrier : Type*
  /-- Its retained field structure. -/
  [field : Field carrier]
  /-- The constants are finite. -/
  [finite : Finite carrier]
  /-- The original constants embed in these enlarged constants. -/
  [baseAlgebra : Algebra k carrier]
  /-- The enlarged constants are finite over the original constants. -/
  [finiteDimensional : FiniteDimensional k carrier]
  /-- Their actual action on the fixed native stage. -/
  [stageAlgebra : Algebra carrier stage.carrier]
  /-- The two retained constant actions agree. -/
  [tower : IsScalarTower k carrier stage.carrier]

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {X U : Scheme} [IsIntegral X] [IsNormalIntegral X]
  [IsIntegral U] [IsNormalIntegral U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]
  [Algebra (RatFunc k) U.functionField]
  [originalTower : let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField]
  [FunctionField k U.functionField]

/-- The original constant-cover embedding supplies the enlarged-constant data. -/
noncomputable def constants (n : ℕ) [NeZero n] : Constants (native k Ω c j n) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
  letI : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  letI : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
  letI : IsScalarTower k (RatFunc k) U.functionField := originalTower
  letI : Algebra k Ω :=
    ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
  letI : IsScalarTower k U.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let C := (finiteConstantsInClosure k κ n).toIntermediateField
  exact
    { carrier := C
      field := inferInstance
      finite := finite_finiteConstantsInClosure k κ n
      baseAlgebra := inferInstance
      finiteDimensional := (finiteConstantsInClosure k κ n).finiteDimensional
      stageAlgebra := constantDegreeStageConstantAlgebra k κ Ω (j ≫ c) n
      tower := constantDegreeStageConstant_isScalarTower k κ Ω (j ≫ c) n }

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
