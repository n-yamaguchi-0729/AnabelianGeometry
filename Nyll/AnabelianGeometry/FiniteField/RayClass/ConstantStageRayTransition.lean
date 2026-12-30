/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.DSimpPercent

public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayData
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageRestrictedTransfer
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.GeometricNativeRayTransfer

/-!
# Original ray transitions with fixed curve scalars

The actual native ray transition uses the original function-field algebra,
its unchanged ambient composite, and the original boundary modulus. These
computational inputs are fixed before the stage labels are supplied.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve FunctionField FunctionField.RayClass

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

/-- The original composite closure action, shared by all native transitions. -/
theorem originalAmbientScalarTower
    (k Ω : Type) [Field k] [Field Ω] {X U : Scheme} [IsIntegral U]
    [Algebra U.functionField Ω] (c : X ⟶ Spec (.of k)) (j : U ⟶ X) :
    let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    IsScalarTower k U.functionField Ω := by
  intro base closure
  exact IsScalarTower.of_algebraMap_eq' rfl

variable (k Ω : Type) [baseField : Field k] [baseFinite : Finite k]
  [ambientField : Field Ω]
  {X U : Scheme} [IsIntegral X] [IsIntegral U]
  [originalClosureAlgebra : Algebra U.functionField Ω]
  [originalSepClosure : IsSepClosure U.functionField Ω] [ambientSepClosed : IsSepClosed Ω]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]
  [originalRatFuncAlgebra : Algebra (RatFunc k) U.functionField]
  [originalRatFuncTower : let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField]
  [originalFunctionField : FunctionField k U.functionField]

/-- The original geometric ray transition with the curve's own scalar data and boundary. -/
noncomputable abbrev originalRayTransition :=
  letI : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
  letI : IsScalarTower k (RatFunc k) U.functionField := originalRatFuncTower
  letI : Algebra k Ω :=
    ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
  letI : IsScalarTower k U.functionField Ω := originalAmbientScalarTower k Ω c j
  let originalModulus : FunctionField.RayClass.Modulus k U.functionField :=
    EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus c j
  fun (i l : GeometricArtinIndex k U.functionField Ω) (hil : i ≤ l) =>
    geometricNativeRayTransition k U.functionField Ω originalModulus
      (EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus_le_one c j) i l hil

/-- The original restricted-product transition with the same curve scalars and boundary. -/
noncomputable abbrev originalRestrictedRayTransition :=
  letI : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
  letI : IsScalarTower k (RatFunc k) U.functionField := originalRatFuncTower
  letI : Algebra k Ω :=
    ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
  letI : IsScalarTower k U.functionField Ω := originalAmbientScalarTower k Ω c j
  let originalModulus : FunctionField.RayClass.Modulus k U.functionField :=
    EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus c j
  fun (i l : GeometricArtinIndex k U.functionField Ω) (hil : i ≤ l) =>
    show RestrictedProduct (native k Ω c j i.degree) →*
        RestrictedProduct (native k Ω c j l.degree) from
      geometricRestrictedRayTransition k U.functionField Ω originalModulus
        (EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus_le_one c j) i l hil

/-- The original Artin map using precisely the raw geometric stage presentation. -/
private noncomputable abbrev originalNativeArtin :=
  letI : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
  letI : IsScalarTower k (RatFunc k) U.functionField := originalRatFuncTower
  letI : Algebra k Ω :=
    ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
  letI : IsScalarTower k U.functionField Ω := originalAmbientScalarTower k Ω c j
  let originalModulus : FunctionField.RayClass.Modulus k U.functionField :=
    EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus c j
  fun (i : GeometricArtinIndex k U.functionField Ω) =>
    geometricNativeArtin k U.functionField Ω originalModulus i

omit [IsSepClosure U.functionField Ω] in
/-- One stored native Artin value equals its original geometric-stage value. -/
private theorem originalNativeArtin_eq :
    let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) U.functionField := originalRatFuncTower
    let : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let : IsScalarTower k U.functionField Ω := originalAmbientScalarTower k Ω c j
    let originalModulus : FunctionField.RayClass.Modulus k U.functionField :=
      EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus c j
    ∀ (i : GeometricArtinIndex k U.functionField Ω)
      (a : RestrictedProduct (native k Ω c j i.degree)),
    artin (native k Ω c j i.degree) a =
      geometricNativeArtin k U.functionField Ω
        originalModulus i a := by
  intro base tower closure closureTower originalModulus i a
  dsimp (config := { zetaDelta := true, instances := true }) only
    [RestrictedProduct, RayGroup, artin, native, RayFunctionFieldData.ofFiniteExtension,
      geometricNativeArtin, geometricArtinStageField,
      stageRatFuncAlgebra, stageRatFuncTower, stageFunctionField, stagePrincipalDivisors]

omit [IsSepClosure U.functionField Ω] in
/-- Evaluate the original restricted transition in its raw geometric presentation. -/
private theorem originalRestrictedRayTransition_apply :
    let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) U.functionField := originalRatFuncTower
    let : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let : IsScalarTower k U.functionField Ω := originalAmbientScalarTower k Ω c j
    let originalModulus : FunctionField.RayClass.Modulus k U.functionField :=
      EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus c j
    ∀ (i l : GeometricArtinIndex k U.functionField Ω) (hil : i ≤ l)
      (a : RestrictedProduct (native k Ω c j i.degree)),
    originalRestrictedRayTransition k Ω c j i l hil a =
      geometricRestrictedRayTransition k U.functionField Ω
        originalModulus
        (EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus_le_one c j) i l hil a := by
  intro base tower closure closureTower originalModulus i l hil a
  dsimp (config := { zetaDelta := true, instances := true }) only
    [originalRestrictedRayTransition, RestrictedProduct, native,
      RayFunctionFieldData.ofFiniteExtension, geometricArtinStageField,
      stageRatFuncAlgebra, stageRatFuncTower, stageFunctionField, stagePrincipalDivisors]

/-- Evaluate the original ray transition in its raw geometric presentation. -/
private theorem originalRayTransition_apply :
    let : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let : IsScalarTower k (RatFunc k) U.functionField := originalRatFuncTower
    let : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let : IsScalarTower k U.functionField Ω := originalAmbientScalarTower k Ω c j
    let originalModulus : FunctionField.RayClass.Modulus k U.functionField :=
      EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus c j
    ∀ (i l : GeometricArtinIndex k U.functionField Ω) (hil : i ≤ l)
      (x : RayGroup (native k Ω c j i.degree)),
    originalRayTransition k Ω c j i l hil x =
      geometricNativeRayTransition k U.functionField Ω
        originalModulus
        (EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus_le_one c j) i l hil x := by
  intro base tower closure closureTower originalModulus i l hil x
  dsimp (config := { zetaDelta := true, instances := true }) only [originalRayTransition]

/-- Canonical specialization retaining the original transfer theorem's supplied type. -/
private noncomputable abbrev originalNativeArtin_transfer :=
  let +zeta base : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
  let +zeta tower : IsScalarTower k (RatFunc k) U.functionField := originalRatFuncTower
  let +zeta closure : Algebra k Ω :=
    ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
  let +zeta closureTower : IsScalarTower k U.functionField Ω :=
    originalAmbientScalarTower k Ω c j
  let +zeta originalModulus : FunctionField.RayClass.Modulus k U.functionField :=
    EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus c j
  let +zeta reduced : ∀ v : Place k U.functionField, originalModulus v ≤ 1 :=
    EtaleFundamentalGroups.Inertia.openSourceBoundaryModulus_le_one c j
  by
    with_reducible exact (@geometricNativeArtin_transfer k U.functionField Ω
      baseField baseFinite
      (dsimp% only [inferInstance] (inferInstance : Field U.functionField)) ambientField
      base originalRatFuncAlgebra tower originalFunctionField
      originalClosureAlgebra originalSepClosure ambientSepClosed
      closure closureTower originalModulus
      reduced)

/-- The actual restricted-product transition retains its original native Artin image. -/
theorem originalRayTransition_artin :
    let +zeta _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let +zeta _ : IsScalarTower k (RatFunc k) U.functionField := originalRatFuncTower
    let +zeta _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let +zeta _ : IsScalarTower k U.functionField Ω := originalAmbientScalarTower k Ω c j
    ∀ (i l : GeometricArtinIndex k U.functionField Ω) (hil : i ≤ l)
      (a : RestrictedProduct (native k Ω c j i.degree)),
    artin (native k Ω c j l.degree) (originalRestrictedRayTransition k Ω c j i l hil a) =
      originalRayTransition k Ω c j i l hil (artin (native k Ω c j i.degree) a) := by
  intro i l hil a
  have upper := originalNativeArtin_eq k Ω c j l
    (originalRestrictedRayTransition k Ω c j i l hil a)
  have restricted := originalRestrictedRayTransition_apply k Ω c j i l hil a
  have input := congrArg
    (fun x => (dsimp% only [originalNativeArtin] (originalNativeArtin k Ω c j l)) x)
    restricted
  have transfer := originalNativeArtin_transfer k Ω c j i l hil a
  have lower := originalNativeArtin_eq k Ω c j i a
  have output := congrArg
    (fun x =>
      (dsimp% only [originalRayTransition] (originalRayTransition k Ω c j i l hil)) x)
    lower.symm
  have finish := (originalRayTransition_apply k Ω c j i l hil
    (artin (native k Ω c j i.degree) a)).symm
  have raw := input.trans (transfer.trans (output.trans finish))
  exact @Eq.trans (RayGroup (native k Ω c j l.degree)) _ _ _ upper raw

/-- Original reciprocity with the constant degrees fixed before the stage indices. -/
theorem originalRayTransition_artin_degree :
    let +zeta _ : Algebra k U.functionField := (j ≫ c).functionFieldAlgebra
    let +zeta _ : IsScalarTower k (RatFunc k) U.functionField := originalRatFuncTower
    let +zeta _ : Algebra k Ω :=
      ((algebraMap U.functionField Ω).comp (algebraMap k U.functionField)).toAlgebra
    let +zeta _ : IsScalarTower k U.functionField Ω := originalAmbientScalarTower k Ω c j
    ∀ (n m : ℕ+) (h : (⟨n⟩ : GeometricArtinIndex k U.functionField Ω) ≤ ⟨m⟩),
      let i : GeometricArtinIndex k U.functionField Ω := ⟨n⟩
      let l : GeometricArtinIndex k U.functionField Ω := ⟨m⟩
      ∀ a : RestrictedProduct (native k Ω c j i.degree),
        artin (native k Ω c j l.degree) (originalRestrictedRayTransition k Ω c j i l h a) =
          originalRayTransition k Ω c j i l h (artin (native k Ω c j i.degree) a) := by
  intro n m h i l a
  exact originalRayTransition_artin k Ω c j i l h a

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
