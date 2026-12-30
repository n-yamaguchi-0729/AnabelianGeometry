/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.SourcePlaces

/-! # Function fields of nested finite constant covers -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

/-- The actual finite étale cover induced by an inclusion of constants. -/
abbrev constantCoverSourceCover
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    (E F : IntermediateField k κ)
    [IsFiniteEtale (Spec.algebraMap k E)] [IsFiniteEtale (Spec.algebraMap k F)]
    (hEF : E ≤ F) {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    FiniteEtale ((pullback f).obj (originalConstantFieldCover k E)).left :=
  FiniteEtale.mk (constantIntermediatePullbackMap k κ E F hEF f)

/-- The algebras and scalar towers for one fixed inclusion of function fields. -/
structure ConstantCoverSourceTower (k E F KE KF : Type u)
    [Field k] [Field E] [Field F] [Field KE] [Field KF] [Algebra k E] [Algebra k F]
    (source : Algebra E KE) (target : Algebra F KF) where
  /-- The literal inclusion of the two constant fields. -/
  constants : Algebra E F
  /-- The map induced by the finite étale morphism of covers. -/
  functionFields : Algebra KE KF
  /-- The smaller constants acting on the larger function field. -/
  smallerConstants : Algebra E KF
  /-- Both stages retain the original base field. -/
  baseTower : letI := constants; IsScalarTower k E F
  /-- The enlargement of constants is finite. -/
  finiteConstants : letI := constants; FiniteDimensional E F
  /-- The smaller constants act through the larger constants. -/
  coefficientTower :
    letI := constants
    letI := target
    letI := smallerConstants
    IsScalarTower E F KF
  /-- The smaller constants also act through the smaller function field. -/
  functionFieldTower :
    letI := source
    letI := functionFields
    letI := smallerConstants
    IsScalarTower E KE KF
  /-- The induced extension of function fields is finite. -/
  finiteFunctionFields : letI := functionFields; FiniteDimensional KE KF
  /-- The induced extension of function fields is separable. -/
  separableFunctionFields : letI := functionFields; Algebra.IsSeparable KE KF
  /-- The enlarged constant field generates the extension over the smaller function field. -/
  generatesFunctionField :
    letI := target
    letI := functionFields
    Algebra.adjoin KE (Set.range (algebraMap F KF))  = ⊤

/-- Restrict an upper place along the field map of the chosen finite étale tower. -/
def ConstantCoverSourceTower.restrictPlace
    {k E F KE KF : Type u} [Field k] [Field E] [Field F] [Field KE] [Field KF]
    [Algebra k E] [Algebra k F] {source : Algebra E KE} {target : Algebra F KF}
    (tower : ConstantCoverSourceTower k E F KE KF source target) :
    let _ : Algebra F KF := target
    let _ : Algebra E KE := source
    Place F KF → Place E KE := by
  intro upper lower w
  letI : Algebra E F := tower.constants
  letI : Algebra E KF := tower.smallerConstants
  letI : Algebra KE KF := tower.functionFields
  letI : IsScalarTower E F KF := tower.coefficientTower
  letI : IsScalarTower E KE KF := tower.functionFieldTower
  letI : FiniteDimensional KE KF := tower.finiteFunctionFields
  exact (w.forgetConstants (K := E)).restrict KE

section

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
  [IsFiniteEtale (Spec.algebraMap k E)] [IsFiniteEtale (Spec.algebraMap k F)]
  (hEF : E ≤ F) {C X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
  (c : C ⟶ Spec (.of k)) (j : X ⟶ C) [GeometricallyConnected (j ≫ c)]

local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)
local notation "ZF" => constantBaseChangeCompactification k F (j ≫ c)
local notation "source" => RingHom.toAlgebra (baseToFunctionField
  (constantBaseChangeOpen k E c j ≫ constantBaseChangeCompactificationStructure k E c))
local notation "target" => RingHom.toAlgebra (baseToFunctionField
  (constantBaseChangeOpen k F c j ≫ constantBaseChangeCompactificationStructure k F c))

/-- Obtain the function-field map, finite separability, and coefficient
compatibility from the same finite étale constant-cover morphism. -/
def constantCoverSourceTower : ConstantCoverSourceTower k E F
    (ZE).functionField (ZF).functionField source target := by
  let cover := constantCoverSourceCover k κ E F hEF (j ≫ c)
  letI : ConnectedSpace cover.left := inferInstanceAs (ConnectedSpace ZF)
  letI : CategoryTheory.PreGaloisCategory.IsConnected cover :=
    isConnected_of_connectedSpace_left cover
  letI constants : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  letI : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  letI : FiniteDimensional E F := FiniteDimensional.right k E F
  letI functionFields : Algebra (ZE).functionField (ZF).functionField :=
    finiteEtaleFunctionFieldAlgebra cover
  letI sourceAlgebra : Algebra E (ZE).functionField := source
  letI targetAlgebra : Algebra F (ZF).functionField := target
  letI smallerConstants : Algebra E (ZF).functionField :=
    (targetAlgebra.algebraMap.comp (algebraMap E F)).toAlgebra
  letI coefficientCompatibility : IsScalarTower E F (ZF).functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI functionFieldCompatibility : IsScalarTower E (ZE).functionField (ZF).functionField :=
    constantCoverSource_coefficientTower k κ E F hEF c j
  have generates : Algebra.adjoin (ZE).functionField
      (Set.range (algebraMap F (ZF).functionField)) = ⊤ :=
    (@Algebra.isIntegral_and_adjoin_of_adjoin_original_eq_top E F
      (ZE).functionField (ZF).functionField _ _ _ _ constants inferInstance
      sourceAlgebra smallerConstants targetAlgebra functionFields
      coefficientCompatibility functionFieldCompatibility
      (constantCoverSource_adjoin_constants k κ E F hEF c j)).2
  exact {
    constants := constants
    functionFields := functionFields
    smallerConstants := smallerConstants
    baseTower := inferInstance
    finiteConstants := inferInstance
    coefficientTower := coefficientCompatibility
    functionFieldTower := functionFieldCompatibility
    finiteFunctionFields := finiteDimensional_functionField_of_finiteEtale_isConnected cover
    separableFunctionFields := isSeparable_functionField_of_finiteEtale_isConnected cover
    generatesFunctionField := generates
  }

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

omit [FiniteDimensional k E] in
open FunctionField.RayClass in
/-- The native boundary modulus in the larger constant field is the original
modulus reindexed along the function-field map of the fixed finite étale tower. -/
theorem constantCoverSourceTower_boundaryModulus
    [IsIntegral C] [IsNormalIntegral C] [SmoothOfRelativeDimension 1 c] [IsProper c]
    [GeometricallyConnected c] [IsOpenImmersion j] :
    let tower := constantCoverSourceTower k κ E F hEF c j
    let _ : Algebra E F := tower.constants
    let _ : Algebra E (ZE).functionField := source
    let _ : Algebra F (ZF).functionField := target
    let _ : Algebra (ZE).functionField (ZF).functionField := tower.functionFields
    let _ : Algebra E (ZF).functionField := tower.smallerConstants
    let _ : IsScalarTower E F (ZF).functionField := tower.coefficientTower
    let _ : IsScalarTower E (ZE).functionField (ZF).functionField := tower.functionFieldTower
    let _ : FiniteDimensional (ZE).functionField (ZF).functionField := tower.finiteFunctionFields
    let _ : Algebra.IsIntegral E F := by
      let _ : FiniteDimensional E F := tower.finiteConstants
      exact Algebra.IsIntegral.of_finite E F
    modulusForgetConstants E F (ZF).functionField
        (Inertia.openSourceBoundaryModulus (constantBaseChangeCompactificationStructure k F c)
          (constantBaseChangeOpen k F c j)) =
      reindexAlongPlaces (ZF).functionField
        (Inertia.openSourceBoundaryModulus (constantBaseChangeCompactificationStructure k E c)
          (constantBaseChangeOpen k E c j)) := by
  intro tower constants lower upper fields ground coefficientTower fieldTower finiteFields integral
  exact constantCoverSource_boundaryModulus k κ E F hEF c j

omit [FiniteDimensional k E] in
open FunctionField.RayClass in
/-- At a place of the larger constant cover, the boundary exponent is the
exponent at its restriction along the fixed finite étale tower. -/
theorem constantCoverSourceTower_boundaryModulus_apply
    [IsIntegral C] [IsNormalIntegral C] [SmoothOfRelativeDimension 1 c] [IsProper c]
    [GeometricallyConnected c] [IsOpenImmersion j] :
    let tower := constantCoverSourceTower k κ E F hEF c j
    let _ : Algebra E (ZE).functionField := source
    let _ : Algebra F (ZF).functionField := target
    ∀ w : Place F (ZF).functionField,
      Inertia.openSourceBoundaryModulus (constantBaseChangeCompactificationStructure k F c)
          (constantBaseChangeOpen k F c j) w =
        Inertia.openSourceBoundaryModulus (constantBaseChangeCompactificationStructure k E c)
          (constantBaseChangeOpen k E c j) (tower.restrictPlace w) := by
  intro tower lower upper w
  let : Algebra E F := tower.constants
  let : Algebra E (ZF).functionField := tower.smallerConstants
  let : Algebra (ZE).functionField (ZF).functionField := tower.functionFields
  have : IsScalarTower E F (ZF).functionField := tower.coefficientTower
  have : IsScalarTower E (ZE).functionField (ZF).functionField := tower.functionFieldTower
  have : FiniteDimensional (ZE).functionField (ZF).functionField := tower.finiteFunctionFields
  let m := Inertia.openSourceBoundaryModulus (constantBaseChangeCompactificationStructure k E c)
    (constantBaseChangeOpen k E c j)
  let n := Inertia.openSourceBoundaryModulus (constantBaseChangeCompactificationStructure k F c)
    (constantBaseChangeOpen k F c j)
  let : FiniteDimensional E F := tower.finiteConstants
  let : Algebra.IsIntegral E F := Algebra.IsIntegral.of_finite E F
  let w₀ := w.forgetConstants (K := E)
  have hmod := constantCoverSourceTower_boundaryModulus k κ E F hEF c j
  calc
    n w = modulusForgetConstants E F (ZF).functionField n w₀ :=
      (modulusForgetConstants_forgetConstants E F (ZF).functionField n w).symm
    _ = reindexAlongPlaces (ZF).functionField m w₀ :=
      congrArg (fun q : FunctionField.RayClass.Modulus E (ZF).functionField => q w₀) hmod
    _ = m (w₀.restrict (ZE).functionField) := reindexAlongPlaces_apply m w₀

/-- Each rational place lifts uniquely as a rational place along the actual
finite étale constant cover, using its fixed function-field map for restriction. -/
theorem constantCoverSourceTower_existsUnique_rationalPlace_above
    [Finite k] [IsIntegral C] [IsNormalIntegral C] [SmoothOfRelativeDimension 1 c] [IsProper c]
    [GeometricallyConnected c] [IsOpenImmersion j] :
    let tower := constantCoverSourceTower k κ E F hEF c j
    let _ : Algebra E (ZE).functionField := source
    let _ : Algebra F (ZF).functionField := target
    ∀ v : Place E (ZE).functionField, v.IsRational →
      ∃! w : Place F (ZF).functionField, tower.restrictPlace w = v ∧ w.IsRational := by
  intro tower lower upper v h
  exact constantCoverSource_existsUnique_rationalPlace_above k κ E F hEF c j v h

end

end EtaleFundamentalGroups.Tame
