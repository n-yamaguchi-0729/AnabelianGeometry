/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField
public import Nyll.AlgebraicCurves.Places.Residue.ConstantResidueRationality
public import Nyll.AlgebraicCurves.Places.ValuationRings.EqComapToValuationSubringEq
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NativeConstantCoverGroupComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantIntermediatePullback
public import Nyll.SchemeTheory.FunctionFields.GeometricFullConstants
public import Nyll.SchemeTheory.Morphisms.SmoothGeometricallyIntegral

/-! # Boundary places and rational lifts in a tower of constants -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

open ProCGroups AnabelianGeometry.FiniteField.ArithmeticSection

namespace EtaleFundamentalGroups.Tame

universe u

open AlgebraicCurve FunctionField TopologicalSpace

section NativeConstantSourceRay

attribute [local instance] nativeConstantCoverCompactification_smoothOfRelativeDimension

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  (E F : IntermediateField k κ) [FiniteDimensional k E] [FiniteDimensional k F]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k F)))]
  (hEF : E ≤ F)
  {C X : Scheme.{u}} [IsIntegral C] [IsNormalIntegral C]
  [IsIntegral X] [IsNormalIntegral X]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] (j : X ⟶ C) [IsOpenImmersion j]
  [GeometricallyConnected (j ≫ c)]

local notation "WE" => CategoryTheory.Functor.obj
  (C := FiniteEtale (Spec (CommRingCat.of k))) (D := FiniteEtale X)
  (AlgebraicGeometry.FiniteEtale.pullback (j ≫ c)) (originalConstantFieldCover k E)

local notation "ZE" => constantBaseChangeCompactification k E (j ≫ c)

local notation "ZF" => constantBaseChangeCompactification k F (j ≫ c)

local notation "KE" => AlgebraicGeometry.Scheme.functionField ZE

local notation "KF" => AlgebraicGeometry.Scheme.functionField ZF

local notation "prE" => Limits.pullback.snd (Spec.algebraMap k E) (j ≫ c)

private local instance sourceLiteral_isIntegral
    {Z : Scheme.{u}} [IsIntegral Z] [IsNormalIntegral Z]
    (f : Z ⟶ Spec (.of k)) [GeometricallyConnected f] (L : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k L)))] :
    IsIntegral (Limits.pullback (Spec.algebraMap k L) f : Scheme.{u}) :=
  constantBaseChangeCompactification_isIntegral k L f

omit [Finite k] in
private theorem sourceConstantCover_snd_isFinite {Z : Scheme.{u}}
    (f : Z ⟶ Spec (.of k)) (L : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k L)))] :
    IsFinite (Limits.pullback.snd (Spec.algebraMap k L) f) :=
  (show IsFiniteEtale (Limits.pullback.snd (Spec.algebraMap k L) f) from
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := (show MorphismProperty Scheme.{u} from @IsFiniteEtale))
      (IsPullback.of_hasPullback (Spec.algebraMap k L) f)
      (inferInstanceAs (IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k L)))))).toIsFinite

local instance sourceOpen_smooth : SmoothOfRelativeDimension 1 (j ≫ c) :=
  inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ c))

local notation "cE" => constantBaseChangeCompactificationStructure k E c

local notation "cF" => constantBaseChangeCompactificationStructure k F c

local notation "jE" => constantBaseChangeOpen k E c j

local notation "jF" => constantBaseChangeOpen k F c j

local notation "r" => constantIntermediatePullbackMap k κ E F hEF (j ≫ c)

local notation "rC" => constantIntermediatePullbackMap k κ E F hEF c

local instance sourceNestedCover_connected :
    PreGaloisCategory.IsConnected (FiniteEtale.mk r) := by
  let W := FiniteEtale.mk r
  have : ConnectedSpace W.left := inferInstanceAs (ConnectedSpace ZF)
  exact isConnected_of_connectedSpace_left W

local notation "rDense" =>
  finiteEtale_hom_denseRange_of_isConnected (FiniteEtale.mk r)

private local instance sourceConstantStage_smooth (L : IntermediateField k κ)
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k L)))] :
    SmoothOfRelativeDimension 1
      (constantBaseChangeOpen k L c j ≫ constantBaseChangeCompactificationStructure k L c) := by
  rw [constantBaseChangeOpen_structure]
  have : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
    (IsPullback.of_hasPullback (Spec.algebraMap k L) (j ≫ c)).flip
    (show SmoothOfRelativeDimension 1 (j ≫ c) from inferInstance)

omit [Finite k] [FiniteDimensional k E] in
/-- The boundary of the actual native constant cover is the inverse image
of the original boundary under the actual covering-field restriction. -/
theorem constantCoverSource_original_boundary_restrict :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra X.functionField KE := finiteEtaleFunctionFieldAlgebra WE
    let _ : Algebra k KE := ((algebraMap E KE).comp (algebraMap k E)).toAlgebra
    have _ : IsScalarTower k E KE := IsScalarTower.of_algebraMap_eq' rfl
    have hsq : IsPullback prE (jE ≫ cE) (j ≫ c) (Spec.algebraMap k E) := by
      have hbase : jE ≫ cE = Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c) :=
        constantBaseChangeOpen_structure k E c j
      exact (congrArg (fun q : ZE ⟶ Spec (.of E) =>
        IsPullback prE q (j ≫ c) (Spec.algebraMap k E)) hbase).mpr
          (IsPullback.of_hasPullback (Spec.algebraMap k E) (j ≫ c)).flip
    have _ : IsScalarTower k X.functionField KE :=
      by
        let : IsIntegral (Limits.pullback (Spec.algebraMap k E) (j ≫ c) : Scheme.{u}) :=
          constantBaseChangeCompactification_isIntegral k E (j ≫ c)
        exact IsScalarTower.of_algebraMap_eq (fun a =>
          (functionFieldMap_constantPullback_commutes (j ≫ c) prE (jE ≫ cE) hsq
          (finiteEtale_hom_denseRange_of_isConnected WE) a).symm)
    have _ : FiniteDimensional X.functionField KE :=
      finiteDimensional_functionField_of_finiteEtale_isConnected WE
    ∀ v : Place E KE, v ∈ Inertia.openSourceBoundaryPlaces cE jE ↔
      (v.forgetConstants (K := k)).restrict X.functionField ∈
        Inertia.openSourceBoundaryPlaces c j := by
  intro originalAlgebra coefficient fieldAlgebra groundAlgebra coefficientTower
    hsq fieldTower finiteField v
  let p₀ := X.fromSpecStalk (genericPoint X)
  let pE := (ZE).fromSpecStalk (genericPoint ZE)
  have hp₀ : p₀ ≫ (j ≫ c) =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) :=
    fromSpecStalk_genericPoint_comp_base (j ≫ c)
  have hpE : pE ≫ (jE ≫ cE) = Spec.map (CommRingCat.ofHom (algebraMap E KE)) :=
    fromSpecStalk_genericPoint_comp_base (jE ≫ cE)
  have hsource : pE ≫ prE =
      Spec.map (CommRingCat.ofHom (algebraMap X.functionField KE)) ≫ p₀ :=
    (Spec_functionFieldMap_fromSpecStalk prE
      (finiteEtale_hom_denseRange_of_isConnected WE)).symm
  let pC : constantBaseChangeCompactification k E c ⟶ C :=
    Limits.pullback.snd (Spec.algebraMap k E) c
  let : IsFinite pC := sourceConstantCover_snd_isFinite k κ c E
  exact Inertia.genericSourceBoundaryPlaces_restrict_pullback c cE j jE
    p₀ hp₀ pE hpE pC prE
    (coefficientBaseChange_isPullback (originalConstantFieldCover k E).hom c j) hsource v

omit [IsIntegral C] [IsNormalIntegral C] [IsProper c] [GeometricallyConnected c] in
/-- Divisibility of the original residue degree makes the actual place
rational over the enlarged constants, retaining its original valuation ring. -/
theorem constantCoverSource_place_isRational_of_original_degree_dvd :
    let _ : Algebra k X.functionField := (baseToFunctionField (j ≫ c)).toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra X.functionField KE := finiteEtaleFunctionFieldAlgebra WE
    let _ : Algebra k KE := ((algebraMap E KE).comp (algebraMap k E)).toAlgebra
    have _ : IsScalarTower k E KE := IsScalarTower.of_algebraMap_eq' rfl
    have hsq : IsPullback prE (jE ≫ cE) (j ≫ c) (Spec.algebraMap k E) := by
      have hbase : jE ≫ cE = Limits.pullback.fst (Spec.algebraMap k E) (j ≫ c) :=
        constantBaseChangeOpen_structure k E c j
      exact (congrArg (fun q : ZE ⟶ Spec (.of E) =>
        IsPullback prE q (j ≫ c) (Spec.algebraMap k E)) hbase).mpr
          (IsPullback.of_hasPullback (Spec.algebraMap k E) (j ≫ c)).flip
    have _ : IsScalarTower k X.functionField KE :=
      by
        let : IsIntegral (Limits.pullback (Spec.algebraMap k E) (j ≫ c) : Scheme.{u}) :=
          constantBaseChangeCompactification_isIntegral k E (j ≫ c)
        exact IsScalarTower.of_algebraMap_eq (fun a =>
          (functionFieldMap_constantPullback_commutes (j ≫ c) prE (jE ≫ cE) hsq
          (finiteEtale_hom_denseRange_of_isConnected WE) a).symm)
    have _ : FiniteDimensional X.functionField KE :=
      finiteDimensional_functionField_of_finiteEtale_isConnected WE
    ∀ v : Place E KE,
    ((v.forgetConstants (K := k)).restrict X.functionField).deg ∣ Module.finrank k E →
      v.IsRational := by
  intro originalAlgebra coefficient fieldAlgebra groundAlgebra coefficientTower
    hsq fieldTower finiteField v hdegree
  have hSeparable : Algebra.IsSeparable X.functionField KE :=
    isSeparable_functionField_of_finiteEtale_isConnected WE
  let p₀ := X.fromSpecStalk (genericPoint X)
  have hp₀ : p₀ ≫ (j ≫ c) =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) :=
    fromSpecStalk_genericPoint_comp_base (j ≫ c)
  have hCurve : IsCurveOver k X.functionField :=
    CurveModel.genericFieldSource_isCurveOver (j ≫ c) p₀ hp₀
  have hgen := constantPullback_functionField_isIntegral_and_adjoin
    (j ≫ c) prE (jE ≫ cE) hsq (finiteEtale_hom_denseRange_of_isConnected WE)
  exact @Place.isRational_of_constantExtension_degree_dvd k E X.functionField KE
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance originalAlgebra groundAlgebra coefficient fieldAlgebra
    coefficientTower fieldTower inferInstance finiteField hSeparable hCurve hgen.2 v hdegree

omit [Finite k] [FiniteDimensional k E] [FiniteDimensional k F] [IsIntegral C]
  [IsNormalIntegral C] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsOpenImmersion j] in
/-- The actual native covering-field inclusion preserves the literal
coefficient maps of the two original compactified constant covers. -/
theorem constantCoverSource_coefficientTower :
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let _ : Algebra KE KF := ((r).functionFieldMap (rDense)).toAlgebra
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    IsScalarTower E KE KF := by
  intro constantAlgebra sourceAlgebra targetAlgebra fieldAlgebra groundAlgebra
  have hsq : IsPullback r (jF ≫ cF) (jE ≫ cE) (Spec.algebraMap E F) := by
    rw [constantBaseChangeOpen_structure, constantBaseChangeOpen_structure]
    exact constantIntermediatePullbackMap_isPullback k κ E F hEF (j ≫ c)
  exact IsScalarTower.of_algebraMap_eq (fun a =>
    (functionFieldMap_constantPullback_commutes (jE ≫ cE) r (jF ≫ cF) hsq rDense a).symm)

omit [Finite k] [FiniteDimensional k E] [FiniteDimensional k F] [IsIntegral C]
  [IsNormalIntegral C] [SmoothOfRelativeDimension 1 c] [IsProper c]
  [GeometricallyConnected c] [IsOpenImmersion j] in
/-- The actual larger native covering field is generated by the actual
smaller covering field and its literal enlarged constants. -/
theorem constantCoverSource_adjoin_constants :
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let _ : Algebra KE KF := ((r).functionFieldMap (rDense)).toAlgebra
    IntermediateField.adjoin F (Set.range (algebraMap KE KF)) = ⊤ := by
  intro targetAlgebra fieldAlgebra
  let : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
  have hsq : IsPullback r (jF ≫ cF) (jE ≫ cE) (Spec.algebraMap E F) := by
    rw [constantBaseChangeOpen_structure, constantBaseChangeOpen_structure]
    exact constantIntermediatePullbackMap_isPullback k κ E F hEF (j ≫ c)
  exact constantPullback_adjoin_functionFieldMap F (jE ≫ cE) r (jF ≫ cF) hsq
    rDense

omit [Finite k] [FiniteDimensional k E] in
/-- The actual reduced boundary at the larger native constant stage is
the original smaller-stage modulus pulled through the original field map,
after forgetting only the extra finite coefficients. The source and
open-pair squares are proved from the actual nested constant covers. -/
theorem constantCoverSource_boundaryModulus :
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let _ : Algebra KE KF := ((r).functionFieldMap (rDense)).toAlgebra
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    let _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower E KE KF :=
      constantCoverSource_coefficientTower k κ E F hEF c j
    let _ : Algebra.IsIntegral E F := by
      have : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
      have : FiniteDimensional E F := FiniteDimensional.right k E F
      exact Algebra.IsIntegral.of_finite E F
    let _ : FiniteDimensional KE KF := by
      let W : FiniteEtale ZE := FiniteEtale.mk r
      let : IsIntegral ZE := constantBaseChangeCompactification_isIntegral k E (j ≫ c)
      let : IsNormalIntegral ZE :=
        constantBaseChangeCompactification_isNormalIntegral k E (j ≫ c)
      let : PreGaloisCategory.IsConnected W := sourceNestedCover_connected k κ E F hEF c j
      exact finiteDimensional_functionField_of_finiteEtale_isConnected W
    RayClass.modulusForgetConstants E F KF (Inertia.openSourceBoundaryModulus cF jF) =
      RayClass.reindexAlongPlaces KF (Inertia.openSourceBoundaryModulus cE jE) := by
  intro constantAlgebra sourceAlgebra targetAlgebra fieldAlgebra groundAlgebra
    coefficientTower fieldTower constantIntegral finiteField
  let pE := (ZE).fromSpecStalk (genericPoint ZE)
  let pF := (ZF).fromSpecStalk (genericPoint ZF)
  have hpE : pE ≫ (jE ≫ cE) = Spec.map (CommRingCat.ofHom (algebraMap E KE)) :=
    fromSpecStalk_genericPoint_comp_base (jE ≫ cE)
  have hpF : pF ≫ (jF ≫ cF) = Spec.map (CommRingCat.ofHom (algebraMap F KF)) :=
    fromSpecStalk_genericPoint_comp_base (jF ≫ cF)
  have hsource : pF ≫ r = Spec.map (CommRingCat.ofHom (algebraMap KE KF)) ≫ pE :=
    (Spec_functionFieldMap_fromSpecStalk r rDense).symm
  exact Inertia.genericSourceBoundaryModulus_pullback cE cF jE jF pE hpE pF hpF rC r
    (constantIntermediatePullbackMap_open_isPullback k κ E F hEF c j) hsource

omit [IsIntegral C] [IsNormalIntegral C] [IsProper c] [GeometricallyConnected c] in
/-- Each rational place of an original native constant stage has a unique
place above it at the larger actual stage, and that place is rational over
the larger constants. The original source-field inclusion is retained. -/
theorem constantCoverSource_existsUnique_rationalPlace_above :
    let _ : Finite E := Module.finite_of_finite k
    let _ : Finite F := Module.finite_of_finite k
    let _ : Algebra E F := (IntermediateField.inclusion hEF).toRingHom.toAlgebra
    let _ : Algebra E KE := (baseToFunctionField (jE ≫ cE)).toAlgebra
    let _ : Algebra F KF := (baseToFunctionField (jF ≫ cF)).toAlgebra
    let _ : Algebra KE KF := ((r).functionFieldMap (rDense)).toAlgebra
    let _ : Algebra E KF := ((algebraMap F KF).comp (algebraMap E F)).toAlgebra
    have _ : IsScalarTower E F KF := IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower E KE KF :=
      constantCoverSource_coefficientTower k κ E F hEF c j
    have _ : IsScalarTower k E F :=
      IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
    have _ : FiniteDimensional E F := FiniteDimensional.right k E F
    have _ : FiniteDimensional KE KF := by
      let W : FiniteEtale ZE := FiniteEtale.mk r
      let : IsIntegral ZE := constantBaseChangeCompactification_isIntegral k E (j ≫ c)
      let : IsNormalIntegral ZE :=
        constantBaseChangeCompactification_isNormalIntegral k E (j ≫ c)
      let : PreGaloisCategory.IsConnected W := sourceNestedCover_connected k κ E F hEF c j
      exact finiteDimensional_functionField_of_finiteEtale_isConnected W
    ∀ (v : Place E KE), v.IsRational →
      ∃! w : Place F KF, (w.forgetConstants (K := E)).restrict KE = v ∧ w.IsRational := by
  intro finiteE finiteF constantAlgebra sourceAlgebra targetAlgebra fieldAlgebra
    groundAlgebra coefficientTower fieldTower constantTower finiteConstants finiteField v hrat
  have : Algebra.IsSeparable KE KF :=
    isSeparable_functionField_of_finiteEtale_isConnected (FiniteEtale.mk r)
  have hsq : IsPullback r (jF ≫ cF) (jE ≫ cE) (Spec.algebraMap E F) := by
    rw [constantBaseChangeOpen_structure, constantBaseChangeOpen_structure]
    exact constantIntermediatePullbackMap_isPullback k κ E F hEF (j ≫ c)
  have hgen := constantPullback_functionField_isIntegral_and_adjoin
    (jE ≫ cE) r (jF ≫ cF) hsq
      rDense
  have : GeometricallyConnected (jE ≫ cE) := by
    rw [constantBaseChangeOpen_structure]
    exact MorphismProperty.of_isPullback (P := @GeometricallyConnected)
      (IsPullback.of_hasPullback (Spec.algebraMap k E) (j ≫ c)).flip
      (show GeometricallyConnected (j ≫ c) from inferInstance)
  have : GeometricallyIntegral (jE ≫ cE) :=
    Smooth.geometricallyIntegral_of_geometricallyConnected (jE ≫ cE)
  let pE := (ZE).fromSpecStalk (genericPoint ZE)
  have hpE : pE ≫ (jE ≫ cE) = Spec.map (CommRingCat.ofHom (algebraMap E KE)) :=
    fromSpecStalk_genericPoint_comp_base (jE ≫ cE)
  have : IsCurveOver E KE := CurveModel.genericFieldSource_isCurveOver (jE ≫ cE) pE hpE
  have hconst : ∀ a : KE, IsAlgebraic E a → a ∈ (algebraMap E KE).range :=
    GeometricallyIntegral.genericFieldSource_fullConstants (jE ≫ cE) pE hpE
  obtain ⟨w, hw⟩ := Place.exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
    (K := E) (K' := F) (F := KE) (F' := KF) (M := KE) hgen.2 hconst v
  have hwrat : w.IsRational := Place.isRational_of_constantExtension_degree_dvd hgen.2 w (by
    rw [hw, (v.isRational_iff_deg_eq_one).mp hrat]
    exact one_dvd _)
  refine ⟨w, ⟨hw, hwrat⟩, ?_⟩
  intro w' hw'
  exact Place.eq_of_comap_toValuationSubring_eq_of_isRational
    (constantCoverSource_adjoin_constants k κ E F hEF c j) v hrat w' w
    (congrArg Place.toValuationSubring hw'.1) (congrArg Place.toValuationSubring hw)

end NativeConstantSourceRay

end EtaleFundamentalGroups.Tame
