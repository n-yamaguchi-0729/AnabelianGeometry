/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRaySource
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageBoundary
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GenericMarkedRayReconstruction
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStagePointCoordinates
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedPointNaturality
public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedBasePointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.FirstRayReconstruction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FiniteConstantRayReindex
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Mathlib.Basic.Finite.Defs
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceClosure

/-!
# Point, place, and ray maps on the actual constant stages

The marked isomorphism reconstructs the closed points, places and ray
quotient on each actual constant stage. The finite-constant comparison
identifies the original place and ray maps and their normalized degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve TopologicalSpace
open FunctionField FunctionField.RayClass LocalClassFieldTheory
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] GeometricallyIrreducible.geometricallyConnected
  constantCover_isConnected finite_finiteConstantsInClosure constantField_specMap_isFiniteEtale
  constantStageConstants_isSepClosure
  EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale
  EtaleFundamentalGroups.isNormalIntegral_left_of_isConnected_finiteEtale
  EtaleFundamentalGroups.isLocallyNoetherian_left_finiteEtale

variable (k κ Ω₁ Ω₂ : Type) [Field k] [Fintype k] [Field κ] [Field Ω₁] [Field Ω₂]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁] [IsSepClosed Ω₁]
  [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂] [IsSepClosed Ω₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]

local instance constantStageRayReconstruction_firstOpenGeometricallyIntegral :
    GeometricallyIntegral (j₁ ≫ c₁) := by
  have : Surjective (j₁ ≫ c₁) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j₁ c₁
local instance constantStageRayReconstruction_secondOpenGeometricallyIntegral :
    GeometricallyIntegral (j₂ ≫ c₂) := by
  have : Surjective (j₂ ≫ c₂) :=
    ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ y⟩⟩
  exact GeometricallyIntegral.comp_of_isOpenImmersion j₂ c₂

variable [Algebra (RatFunc k) U₁.functionField]
  [let : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₁.functionField] [FunctionField k U₁.functionField]
  [Algebra (RatFunc k) U₂.functionField]
  [let : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₂.functionField] [FunctionField k U₂.functionField]
  (n : ℕ) [NeZero n]

local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L₁" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k U₁.functionField Ω₁
    n))
local notation "L₂" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k U₂.functionField Ω₂
    n))
local notation "W₁" =>
  (CategoryTheory.Functor.obj (pullback (j₁ ≫ c₁))) (originalConstantFieldCover k E)
local notation "W₂" =>
  (CategoryTheory.Functor.obj (pullback (j₂ ≫ c₂))) (originalConstantFieldCover k E)
local notation "Y₁" => constantBaseChangeCompactification k E c₁
local notation "Y₂" => constantBaseChangeCompactification k E c₂
local notation "cE₁" => constantBaseChangeCompactificationStructure k E c₁
local notation "cE₂" => constantBaseChangeCompactificationStructure k E c₂
local notation "jE₁" => constantBaseChangeOpen k E c₁ j₁
local notation "jE₂" => constantBaseChangeOpen k E c₂ j₂
local notation "p₁" => constantDegreeStageGenericSource k κ Ω₁ (j₁ ≫ c₁) n
local notation "p₂" => constantDegreeStageGenericSource k κ Ω₂ (j₂ ≫ c₂) n
local notation "s₁" => ξ L₁ (SeparableClosure L₁) ≫ p₁
local notation "s₂" => ξ L₂ (SeparableClosure L₂) ≫ p₂

omit [Fintype k] in
local instance constantStageRayReconstruction_constantsFiniteDimensional [Finite k] :
    FiniteDimensional k E :=
  (finiteConstantsInClosure k κ n).finiteDimensional
local instance constantStageRayReconstruction_constantsFintype : Fintype E := Fintype.ofFinite E
omit [Fintype k] in
local instance constantStageRayReconstruction_firstStageSmooth [Finite k] :
    SmoothOfRelativeDimension 1 cE₁ :=
  inferInstanceAs (SmoothOfRelativeDimension 1
    (Limits.pullback.fst (originalConstantFieldCover k E).hom c₁))
omit [Fintype k] in
local instance constantStageRayReconstruction_secondStageSmooth [Finite k] :
    SmoothOfRelativeDimension 1 cE₂ :=
  inferInstanceAs (SmoothOfRelativeDimension 1
    (Limits.pullback.fst (originalConstantFieldCover k E).hom c₂))
omit [Fintype k] in
local instance constantStageRayReconstruction_firstStageGeometricallyIntegral [Finite k] :
    GeometricallyIntegral cE₁ :=
  inferInstanceAs (GeometricallyIntegral
    (Limits.pullback.fst (originalConstantFieldCover k E).hom c₁))
omit [Fintype k] in
local instance constantStageRayReconstruction_secondStageGeometricallyIntegral [Finite k] :
    GeometricallyIntegral cE₂ :=
  inferInstanceAs (GeometricallyIntegral
    (Limits.pullback.fst (originalConstantFieldCover k E).hom c₂))
omit [Fintype k] in
local instance constantStageRayReconstruction_firstStageOpenConnected [Finite k] :
    GeometricallyConnected (jE₁ ≫ cE₁) := by
  rw [constantBaseChangeOpen_structure]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from @GeometricallyConnected))
    (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j₁ ≫ c₁)).flip
    (inferInstance : GeometricallyConnected (j₁ ≫ c₁))
omit [Fintype k] in
local instance constantStageRayReconstruction_secondStageOpenConnected [Finite k] :
    GeometricallyConnected (jE₂ ≫ cE₂) := by
  rw [constantBaseChangeOpen_structure]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := (show MorphismProperty Scheme from @GeometricallyConnected))
    (IsPullback.of_hasPullback (originalConstantFieldCover k E).hom (j₂ ≫ c₂)).flip
    (inferInstance : GeometricallyConnected (j₂ ≫ c₂))
omit [Fintype k] in
local instance constantStageRayReconstruction_firstStageAffine [Finite k] : IsAffine (W₁).left := by
  have : IsAffineHom (show (W₁).left ⟶ U₁ from (W₁).hom) :=
    (show IsFiniteEtale (W₁).hom from (W₁).prop).toIsFinite.toIsAffineHom
  exact isAffine_of_isAffineHom (X := (W₁).left) (Y := U₁) (W₁).hom
omit [Fintype k] in
local instance constantStageRayReconstruction_secondStageAffine [Finite k] :
    IsAffine (W₂).left := by
  have : IsAffineHom (show (W₂).left ⟶ U₂ from (W₂).hom) :=
    (show IsFiniteEtale (W₂).hom from (W₂).prop).toIsFinite.toIsAffineHom
  exact isAffine_of_isAffineHom (X := (W₂).left) (Y := U₂) (W₂).hom

local notation "hp₁" => constantStageGenericSource_base k κ Ω₁ c₁ j₁ n
local notation "hp₂" => constantStageGenericSource_base k κ Ω₂ c₂ j₂ n
local notation "vE₁" => genericSourcePlaceEquiv cE₁ jE₁ p₁ hp₁
local notation "vE₂" => genericSourcePlaceEquiv cE₂ jE₂ p₂ hp₂
local notation "mE₁" => genericSourceBoundaryModulus cE₁ jE₁ p₁ hp₁
local notation "mE₂" => genericSourceBoundaryModulus cE₂ jE₂ p₂ hp₂
local notation "m₁" => reindexAlongPlaces L₁
  (openSourceBoundaryModulus c₁ j₁ : FunctionField.RayClass.Modulus k U₁.functionField)
local notation "m₂" => reindexAlongPlaces L₂
  (openSourceBoundaryModulus c₂ j₂ : FunctionField.RayClass.Modulus k U₂.functionField)
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "πN₁" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁)) s₁
local notation "πN₂" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂)) s₂

local notation "rE₁" =>
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁) :
    CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma W₁) ⟶
      Spec (CommRingCat.of E))
local notation "rE₂" =>
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂) :
    CategoryTheory.Comma.left (CategoryTheory.MorphismProperty.Comma.toComma W₂) ⟶
      Spec (CommRingCat.of E))
local notation "hrE₁" => (constantBaseChangeOpen_structure k E c₁ j₁ : jE₁ ≫ cE₁ = rE₁)
local notation "hrE₂" => (constantBaseChangeOpen_structure k E c₂ j₂ : jE₂ ≫ cE₂ = rE₂)

variable (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

omit [Fintype k] in
local instance constantStageRayReconstruction_constantsCharP [Finite k] : CharP E q :=
  charP_of_injective_algebraMap (algebraMap k E).injective q

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)).toMonoidHom.ker)
  (he : ∀ z, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ω₂)) (e z) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ω₁)) z)
  (hhyperbolic₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "eN" => constantStageMarkedEquiv k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he
local notation "heN" => constantStageMarkedEquiv_over_base
  k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he
local notation "hhyperE₁" => (Iff.mpr (constantCover_hyperbolic_iff k E κ c₁ j₁)) hhyperbolic₁
local notation "hhyperE₂" => (Iff.mpr (constantCover_hyperbolic_iff k E κ c₂ j₂)) hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The closed points recovered from this same native stage map. -/
noncomputable def constantStageClosedBaseEquiv :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    closedPoints Y₁ ≃ closedPoints Y₂ := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
  let stageMarked := eN
  let stageMarking := heN
  intro firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion
  let nativeStructure₁ : (W₁).left ⟶ Spec (.of E) := rE₁
  let nativeStructure₂ : (W₂).left ⟶ Spec (.of E) := rE₂
  have firstStructure : jE₁ ≫ cE₁ = nativeStructure₁ := hrE₁
  have secondStructure : jE₂ ≫ cE₂ = nativeStructure₂ := hrE₂
  exact genericMarkedClosedBaseEquivOfSigma_of_structure_eq
    E κ cE₁ cE₂ jE₁ jE₂ p₁ p₂ sigma p hpSigma q hpq
    nativeStructure₁ nativeStructure₂ firstStructure secondStructure
    stageMarked stageMarking hhyperE₁ hhyperE₂

local notation "eX" => constantStageClosedBaseEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

local notation "πC₁" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁))
  (AlgebraicGeometry.Scheme.genericExtensionMorphism (CategoryTheory.Comma.left
    (CategoryTheory.MorphismProperty.Comma.toComma W₁)) (SeparableClosure L₁))
local notation "πC₂" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂))
  (AlgebraicGeometry.Scheme.genericExtensionMorphism (CategoryTheory.Comma.left
    (CategoryTheory.MorphismProperty.Comma.toComma W₂)) (SeparableClosure L₂))
local notation "B₁" => constantStageCanonicalClosedPointEquiv k κ Ω₁ c₁ j₁ n
local notation "B₂" => constantStageCanonicalClosedPointEquiv k κ Ω₂ c₂ j₂ n
local notation "ψ₁" => constantStageCanonicalFirstPreimageEquiv k κ Ω₁ c₁ j₁ n
local notation "ψ₂" => constantStageCanonicalFirstPreimageEquiv k κ Ω₂ c₂ j₂ n
local notation "A₁" => sourceGenericPointFirstEquiv p₁ E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁))
local notation "A₂" => sourceGenericPointFirstEquiv p₂ E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂))
local notation "e¹" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "eN¹" => firstEquivOfMarked sigma πN₁ πN₂ eN heN
local notation "F₀" => firstCoverClosedPointEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The independently recovered native stage center is the center of
the same original first-cover point under the original marked map. The
actual first square and separatedness prove the comparison. -/
theorem constantStageClosedBaseEquiv_base_originalFirstPoint :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    let _ :
        Algebra (W₁).left.functionField (SeparableClosure L₁) :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ (SeparableClosure L₁)
    let _ :
        Algebra (W₂).left.functionField (SeparableClosure L₂) :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ (SeparableClosure L₂)
    let _ :
        IsSepClosure (W₁).left.functionField (SeparableClosure L₁) :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₁ (SeparableClosure L₁)
    let _ :
        IsSepClosure (W₂).left.functionField (SeparableClosure L₂) :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₂ (SeparableClosure L₂)
    ∀ (x : FirstCoverClosedPoint j₁ Ω₁ π₁),
    eX (firstCoverClosedPointBase jE₁ (SeparableClosure L₁) πC₁ (B₁ x)) =
      firstCoverClosedPointBase jE₂ (SeparableClosure L₂) πC₂ (B₂ (F₀ x)) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
  let stageMarked := eN
  let stageMarking := heN
  intro firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion
    firstStageNativeFunctionFieldAlgebra secondStageNativeFunctionFieldAlgebra
    firstStageNativeFunctionFieldClosure secondStageNativeFunctionFieldClosure x
  let F := (B₁).symm.trans ((F₀).trans B₂)
  have hsquare := constantStageCanonicalFirstSquare
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma e he
  have hcanonical := constantStageCanonicalPointEquivariance
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
  have hF := fun g => hcanonical _ _ (hsquare g)
  have hx := genericMarkedClosedBaseEquivOfSigma_base_of_equivariant_of_structure_eq
    E κ cE₁ cE₂ jE₁ jE₂ p₁ p₂ sigma p hpSigma q hpq
    rE₁ rE₂ hrE₁ hrE₂ stageMarked stageMarking hhyperE₁ hhyperE₂ F hF (B₁ x)
  change eX (firstCoverClosedPointBase jE₁ (SeparableClosure L₁) πC₁ (B₁ x)) =
    firstCoverClosedPointBase jE₂ (SeparableClosure L₂) πC₂
      (B₂ (F₀ ((B₁).symm (B₁ x)))) at hx
  rw [(B₁).symm_apply_apply] at hx
  exact hx

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same recovered closed-point map commutes with the original
finite-constant-cover projections, including nonrational centers. -/
theorem constantStageClosedBaseEquiv_project_original :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    let _ :
        Algebra (W₁).left.functionField (SeparableClosure L₁) :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ (SeparableClosure L₁)
    let _ :
        Algebra (W₂).left.functionField (SeparableClosure L₂) :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ (SeparableClosure L₂)
    let _ :
        IsSepClosure (W₁).left.functionField (SeparableClosure L₁) :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₁ (SeparableClosure L₁)
    let _ :
        IsSepClosure (W₂).left.functionField (SeparableClosure L₂) :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₂ (SeparableClosure L₂)
    ∀ (y : closedPoints Y₁),
    closedBaseEquivOfMarkedSigma k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
        sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
        (finiteSourceClosedPoint ((pullback c₁).obj (originalConstantFieldCover k E)).hom y) =
      finiteSourceClosedPoint ((pullback c₂).obj (originalConstantFieldCover k E)).hom (eX y) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion
    firstStageNativeFunctionFieldAlgebra secondStageNativeFunctionFieldAlgebra
    firstStageNativeFunctionFieldClosure secondStageNativeFunctionFieldClosure y
  obtain ⟨z, rfl⟩ := firstCoverClosedPointBase_surjective jE₁ (SeparableClosure L₁) πC₁ y
  obtain ⟨x, rfl⟩ := (B₁).surjective z
  have hbase₁ : finiteSourceClosedPoint
      ((pullback c₁).obj (originalConstantFieldCover k E)).hom
        (firstCoverClosedPointBase jE₁ (SeparableClosure L₁) πC₁ (B₁ x)) =
      firstCoverClosedPointBase j₁ Ω₁ π₁ x :=
    Subtype.ext (constantStageCanonicalClosedPointEquiv_original_base k κ Ω₁ c₁ j₁ n x)
  rw [hbase₁, closedBaseEquivOfMarkedSigma_base,
    constantStageClosedBaseEquiv_base_originalFirstPoint]
  exact (Subtype.ext (constantStageCanonicalClosedPointEquiv_original_base
    k κ Ω₂ c₂ j₂ n (F₀ x))).symm

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Original first elements with the same arithmetic label act
compatibly on the recovered stage centers. The original marked first
map supplies equivariance, and the geometric difference fixes the center. -/
theorem constantStageClosedBaseEquiv_smul_originalFirst :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ (g₁ : ArithmeticFirstQuotient (π₁).toMonoidHom.ker)
        (g₂ : ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
        (_ : arithmeticFirstProjection π₂ g₂ = arithmeticFirstProjection π₁ g₁)
        (x : FirstCoverClosedPoint j₁ Ω₁ π₁),
    eX (constantStageClosedPointOfOriginalFirst k κ Ω₁ c₁ j₁ n (g₁ • x)) =
      constantStageClosedPointOfOriginalFirst k κ Ω₂ c₂ j₂ n (g₂ • F₀ x) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion g₁ g₂
    hlabel x
  have h := constantStageClosedBaseEquiv_base_originalFirstPoint
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ (g₁ • x)
  change eX (constantStageClosedPointOfOriginalFirst k κ Ω₁ c₁ j₁ n (g₁ • x)) =
    constantStageClosedPointOfOriginalFirst k κ Ω₂ c₂ j₂ n (F₀ (g₁ • x)) at h
  have hsmul := firstCoverClosedPointMapOfMarkedSigma_smul
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ g₁ x
  have hcenter := congrArg (constantStageClosedPointOfOriginalFirst k κ Ω₂ c₂ j₂ n) hsmul
  exact (h.trans hcenter).trans (constantStageClosedPointOfOriginalFirst_smul_eq_of_arithmetic_eq
    k κ Ω₂ c₂ j₂ n (e¹ g₁) g₂
    ((firstEquivOfMarked_over_base sigma π₁ π₂ e he g₁).trans hlabel.symm) (F₀ x))

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The native place map over the actual enlarged finite constants. -/
def constantStageFiniteConstantPlaceEquiv :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    Place E L₁ ≃ Place E L₂ := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion
  exact genericFirstPlaceEquiv cE₁ jE₁ p₁ hp₁ cE₂ jE₂ p₂ hp₂ eX

local notation "vE" => constantStageFiniteConstantPlaceEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The place map retains the actual recovered closed center. -/
theorem constantStageFiniteConstantPlaceEquiv_apply :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ (x : closedPoints Y₁),
    vE (vE₁ x) = vE₂ (eX x) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion x
  exact genericFirstPlaceEquiv_apply cE₁ jE₁ p₁ hp₁ cE₂ jE₂ p₂ hp₂ eX x

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The recovered stage places use the original coefficient field of
the geometric Artin system while keeping the same valuation rings. -/
def constantStageRayPlaceEquiv :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    Place k L₁ ≃ Place k L₂ := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion
  exact
    (Place.constantFieldEquiv k E : Place k L₁ ≃ Place E L₁).trans
        ((vE).trans (Place.constantFieldEquiv k E : Place k L₂ ≃ Place E L₂).symm)

local notation "v" => constantStageRayPlaceEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual original closed center is retained after forgetting
the finite constant enlargement. -/
theorem constantStageRayPlaceEquiv_apply :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ (x : closedPoints Y₁),
    v ((vE₁ x).forgetConstants (K := k)) = (vE₂ (eX x)).forgetConstants (K := k) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion x
  change (vE ((Place.constantFieldEquiv k E)
      ((Place.constantFieldEquiv k E).symm (vE₁ x)))).forgetConstants (K := k) = _
  rw [Equiv.apply_symm_apply, constantStageFiniteConstantPlaceEquiv_apply]

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual stage place correspondence restricts to the original
place correspondence reconstructed from the same marked map. -/
theorem constantStageRayPlaceEquiv_restrict_original :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ (w : Place k L₁),
    originalFirstPlaceEquiv c₁ j₁ c₂ j₂
        (closedBaseEquivOfMarkedSigma k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
          sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂)
        (w.restrict U₁.functionField) =
      (v w).restrict U₂.functionField := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion w
  obtain ⟨y, rfl⟩ :=
    ((vE₁).trans (Place.constantFieldEquiv k E : Place k L₁ ≃ Place E L₁).symm).surjective w
  change originalFirstPlaceEquiv c₁ j₁ c₂ j₂
      (closedBaseEquivOfMarkedSigma k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
        sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂)
      (((vE₁ y).forgetConstants (K := k)).restrict U₁.functionField) =
    (v ((vE₁ y).forgetConstants (K := k))).restrict U₂.functionField
  rw [constantStageRayPlaceEquiv_apply, constantStageSourcePlace_restrict,
    constantStageSourcePlace_restrict, originalFirstPlaceEquiv_apply]
  exact congrArg (openSourcePlaceEquiv c₂ j₂)
    (constantStageClosedBaseEquiv_project_original
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ y)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same stage places preserve the literal base-changed original
boundary modulus, including nonsplit original boundary points. -/
theorem constantStageRayPlaceEquiv_modulus :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _baseStageTower₁ : IsScalarTower k U₁.functionField L₁ :=
      IntermediateField.isScalarTower L₁
    let _baseStageTower₂ : IsScalarTower k U₂.functionField L₂ :=
      IntermediateField.isScalarTower L₂
    let _stageFiniteDimensional₁ : FiniteDimensional U₁.functionField L₁ :=
      (fullConstantDegreeStage k U₁.functionField Ω₁ n).finiteDimensional
    let _stageFiniteDimensional₂ : FiniteDimensional U₂.functionField L₂ :=
      (fullConstantDegreeStage k U₂.functionField Ω₂ n).finiteDimensional
    let sourceModulus₁ : FunctionField.RayClass.Modulus k U₁.functionField :=
      openSourceBoundaryModulus c₁ j₁
    let sourceModulus₂ : FunctionField.RayClass.Modulus k U₂.functionField :=
      openSourceBoundaryModulus c₂ j₂
    let stageModulus₁ : FunctionField.RayClass.Modulus k L₁ :=
      reindexAlongPlaces L₁ sourceModulus₁
    let stageModulus₂ : FunctionField.RayClass.Modulus k L₂ :=
      reindexAlongPlaces L₂ sourceModulus₂
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ (w : Place k L₁),
    stageModulus₂ (v w) = stageModulus₁ w := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
  let stageMarked := eN
  let stageMarking := heN
  intro firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseStageTower₁ baseStageTower₂
    stageFiniteDimensional₁ stageFiniteDimensional₂
    sourceModulus₁ sourceModulus₂ stageModulus₁ stageModulus₂
    firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion w
  have hboundary := genericMarkedClosedBaseEquivOfSigma_boundary_of_structure_eq
    E κ cE₁ cE₂ jE₁ jE₂ p₁ p₂ sigma p hpSigma q hpq
    rE₁ rE₂ hrE₁ hrE₂ stageMarked stageMarking hhyperE₁ hhyperE₂
  have hmod := genericFirstPlaceEquiv_modulus cE₁ jE₁ p₁ hp₁ cE₂ jE₂ p₂ hp₂
    eX hboundary (w.extendConstants E)
  change mE₂ (vE (w.extendConstants E)) = mE₁ (w.extendConstants E) at hmod
  calc
    stageModulus₂ (v w) = modulusForgetConstants k E L₂ mE₂ (v w) :=
      congrArg (fun M : FunctionField.RayClass.Modulus k L₂ => M (v w))
        (constantStageBoundaryModulus_eq_baseChange k κ Ω₂ c₂ j₂ n).symm
    _ = mE₂ (vE (w.extendConstants E)) :=
      modulusForgetConstants_forgetConstants k E L₂ mE₂ (vE (w.extendConstants E))
    _ = mE₁ (w.extendConstants E) := hmod
    _ = modulusForgetConstants k E L₁ mE₁ w :=
      (modulusForgetConstants_apply k E L₁ mE₁ w).symm
    _ = stageModulus₁ w := congrArg (fun M : FunctionField.RayClass.Modulus k L₁ => M w)
      (constantStageBoundaryModulus_eq_baseChange k κ Ω₁ c₁ j₁ n)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual native ray map over the finite constants of this stage. -/
noncomputable def constantStageFiniteConstantRayEquiv :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ [Algebra (RatFunc E) L₁] [IsScalarTower E (RatFunc E) L₁] [FunctionField E L₁]
      [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc E) L₂] [IsScalarTower E (RatFunc E) L₂] [FunctionField E L₂]
      [HasPrincipalDivisors E L₂],
    (localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup mE₁) ≃ₜ*
      (localAbsoluteAbelianProfinite L₂ ⧸ artinRaySubgroup mE₂) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
  let stageMarked := eN
  let stageMarking := heN
  intro firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion _ _ _ _
    _ _ _ _
  let nativeStructure₁ : (W₁).left ⟶ Spec (.of E) := rE₁
  let nativeStructure₂ : (W₂).left ⟶ Spec (.of E) := rE₂
  have firstStructure : jE₁ ≫ cE₁ = nativeStructure₁ := hrE₁
  have secondStructure : jE₂ ≫ cE₂ = nativeStructure₂ := hrE₂
  exact genericMarkedRayEquivOfSigma_of_structure_eq E κ cE₁ cE₂ jE₁ jE₂ p₁ hp₁ p₂ hp₂
    sigma p hpSigma q hpq nativeStructure₁ nativeStructure₂ firstStructure secondStructure
    stageMarked stageMarking hhyperE₁ hhyperE₂

local notation "γE" => constantStageFiniteConstantRayEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

local notation "boundaryRay₁" => constantStageBoundaryRayEquiv k κ Ω₁ c₁ j₁ n
local notation "boundaryRay₂" => constantStageBoundaryRayEquiv k κ Ω₂ c₂ j₂ n

/-- The arithmetic abelianization of the actual native stage marked map, with its
source group and arithmetic-kernel instances fixed by their proved suppliers. -/
public def constantStageRayNativeAbelianEquiv :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    TopologicalAbelianization π₁ᵉᵗ(s₁) ≃ₜ* TopologicalAbelianization π₁ᵉᵗ(s₂) := by
  intro noethX₁ noethX₂ noethU₁ noethU₂
  let nativeMarked := eN
  let nativeMarkedOverBase := heN
  intro baseAlgebra₁ closureAlgebra₁ closureTower₁ baseAlgebra₂ closureAlgebra₂ closureTower₂
  let _ : T1Space Gal(κ/k) :=
    constantStageGalois_t1Space k κ ‹IsSepClosure k κ›
  let nativeTopologicalGroup₁ : IsTopologicalGroup (Aut (fiber
    (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁)) s₁)) :=
    constantStageSource_isTopologicalGroup k κ Ω₁ (j₁ ≫ c₁) n
  let nativeTopologicalGroup₂ : IsTopologicalGroup (Aut (fiber
    (X := Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂)) s₂)) :=
    constantStageSource_isTopologicalGroup k κ Ω₂ (j₂ ≫ c₂) n
  let _ : T1Space Gal(κ/E) :=
    constantStageGalois_t1Space E κ (constantStageConstants_isSepClosure k κ n)
  let nativeProjection₁ : π₁ᵉᵗ(s₁) →ₜ* Gal(κ/E) := πN₁
  let nativeProjection₂ : π₁ᵉᵗ(s₂) →ₜ* Gal(κ/E) := πN₂
  let nativeKernelCompact₁ : CompactSpace nativeProjection₁.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker nativeProjection₁
  let nativeKernelCompact₂ : CompactSpace nativeProjection₂.toMonoidHom.ker :=
    ProCGroups.ContinuousMonoidHom.compactSpace_ker nativeProjection₂
  exact @arithmeticAbelianEquivOfMarked (P := π₁ᵉᵗ(s₁)) (Q := π₁ᵉᵗ(s₂))
    (inferInstance : Group π₁ᵉᵗ(s₁)) (inferInstance : TopologicalSpace π₁ᵉᵗ(s₁))
    nativeTopologicalGroup₁ (inferInstance : CompactSpace π₁ᵉᵗ(s₁))
    (inferInstance : T2Space π₁ᵉᵗ(s₁))
    (inferInstance : Group π₁ᵉᵗ(s₂)) (inferInstance : TopologicalSpace π₁ᵉᵗ(s₂))
    nativeTopologicalGroup₂ (inferInstance : CompactSpace π₁ᵉᵗ(s₂))
    (inferInstance : T2Space π₁ᵉᵗ(s₂)) (Γ := Gal(κ/E))
    (inferInstance : Group Gal(κ/E)) (inferInstance : TopologicalSpace Gal(κ/E))
    sigma nativeProjection₁ nativeProjection₂ nativeKernelCompact₁ nativeKernelCompact₂
    nativeMarked nativeMarkedOverBase

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The stage ray map is induced by the arithmetic abelianization of
the exact same native stage mixed map. -/
theorem constantStageFiniteConstantRayEquiv_abelian :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let nativeAbelian := constantStageRayNativeAbelianEquiv
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n) (sigma := sigma) (e := e) (he := he)
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ [Algebra (RatFunc E) L₁] [IsScalarTower E (RatFunc E) L₁] [FunctionField E L₁]
      [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc E) L₂] [IsScalarTower E (RatFunc E) L₂] [FunctionField E L₂]
      [HasPrincipalDivisors E L₂],
    ∀ (a : TopologicalAbelianization π₁ᵉᵗ(s₁)),
    γE (genericBoundaryRayAbelianHom cE₁ jE₁ p₁ hp₁ a) =
      genericBoundaryRayAbelianHom cE₂ jE₂ p₂ hp₂
        (nativeAbelian a) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
  let stageMarked := eN
  let stageMarking := heN
  intro nativeAbelian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion _ _ _ _
    _ _ _ _ a
  have h := genericMarkedRayEquivOfSigma_abelian_of_structure_eq
    E κ cE₁ cE₂ jE₁ jE₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq
    rE₁ rE₂ hrE₁ hrE₂ stageMarked stageMarking hhyperE₁ hhyperE₂ a
  exact h

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The native ray isomorphism in the original geometric-system moduli. -/
def constantStageRayEquiv :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _baseStageTower₁ : IsScalarTower k U₁.functionField L₁ :=
      IntermediateField.isScalarTower L₁
    let _baseStageTower₂ : IsScalarTower k U₂.functionField L₂ :=
      IntermediateField.isScalarTower L₂
    let _stageFiniteDimensional₁ : FiniteDimensional U₁.functionField L₁ :=
      (fullConstantDegreeStage k U₁.functionField Ω₁ n).finiteDimensional
    let _stageFiniteDimensional₂ : FiniteDimensional U₂.functionField L₂ :=
      (fullConstantDegreeStage k U₂.functionField Ω₂ n).finiteDimensional
    let sourceModulus₁ : FunctionField.RayClass.Modulus k U₁.functionField :=
      openSourceBoundaryModulus c₁ j₁
    let sourceModulus₂ : FunctionField.RayClass.Modulus k U₂.functionField :=
      openSourceBoundaryModulus c₂ j₂
    let stageModulus₁ : FunctionField.RayClass.Modulus k L₁ :=
      reindexAlongPlaces L₁ sourceModulus₁
    let stageModulus₂ : FunctionField.RayClass.Modulus k L₂ :=
      reindexAlongPlaces L₂ sourceModulus₂
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ [Algebra (RatFunc k) L₁] [IsScalarTower k (RatFunc k) L₁] [FunctionField k L₁]
      [Algebra (RatFunc E) L₁] [IsScalarTower E (RatFunc E) L₁] [FunctionField E L₁]
      [HasPrincipalDivisors k L₁] [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc k) L₂] [IsScalarTower k (RatFunc k) L₂] [FunctionField k L₂]
      [Algebra (RatFunc E) L₂] [IsScalarTower E (RatFunc E) L₂] [FunctionField E L₂]
      [HasPrincipalDivisors k L₂] [HasPrincipalDivisors E L₂],
    (localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁) ≃*
      (localAbsoluteAbelianProfinite L₂ ⧸ artinRaySubgroup stageModulus₂) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseStageTower₁ baseStageTower₂
    stageFiniteDimensional₁ stageFiniteDimensional₂
    sourceModulus₁ sourceModulus₂ stageModulus₁ stageModulus₂
    firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _
  exact
    (boundaryRay₁).trans ((γE).toMulEquiv.trans (boundaryRay₂).symm)

local notation "γ" => constantStageRayEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original native quotient comparison retains the stage ray map. -/
theorem constantStageRayEquiv_comparison :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _baseStageTower₁ : IsScalarTower k U₁.functionField L₁ :=
      IntermediateField.isScalarTower L₁
    let _baseStageTower₂ : IsScalarTower k U₂.functionField L₂ :=
      IntermediateField.isScalarTower L₂
    let _stageFiniteDimensional₁ : FiniteDimensional U₁.functionField L₁ :=
      (fullConstantDegreeStage k U₁.functionField Ω₁ n).finiteDimensional
    let _stageFiniteDimensional₂ : FiniteDimensional U₂.functionField L₂ :=
      (fullConstantDegreeStage k U₂.functionField Ω₂ n).finiteDimensional
    let sourceModulus₁ : FunctionField.RayClass.Modulus k U₁.functionField :=
      openSourceBoundaryModulus c₁ j₁
    let stageModulus₁ : FunctionField.RayClass.Modulus k L₁ :=
      reindexAlongPlaces L₁ sourceModulus₁
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ [Algebra (RatFunc k) L₁] [IsScalarTower k (RatFunc k) L₁] [FunctionField k L₁]
      [Algebra (RatFunc E) L₁] [IsScalarTower E (RatFunc E) L₁] [FunctionField E L₁]
      [HasPrincipalDivisors k L₁] [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc k) L₂] [IsScalarTower k (RatFunc k) L₂] [FunctionField k L₂]
      [Algebra (RatFunc E) L₂] [IsScalarTower E (RatFunc E) L₂] [FunctionField E L₂]
      [HasPrincipalDivisors k L₂] [HasPrincipalDivisors E L₂],
    ∀ (g : localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁),
    boundaryRay₂ (γ g) = γE (boundaryRay₁ g) := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseStageTower₁ baseStageTower₂
    stageFiniteDimensional₁ stageFiniteDimensional₂
    sourceModulus₁ stageModulus₁
    firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ g
  exact
    (boundaryRay₂).apply_symm_apply _

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Normalized original arithmetic degree is preserved on every stage. -/
theorem constantStageRayEquiv_degree :
    let _noethX₁ : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian c₁
    let _noethX₂ : IsLocallyNoetherian X₂ := LocallyOfFiniteType.isLocallyNoetherian c₂
    let _noethU₁ : IsLocallyNoetherian U₁ := isLocallyNoetherian_of_isOpenImmersion j₁
    let _noethU₂ : IsLocallyNoetherian U₂ := isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _baseStageTower₁ : IsScalarTower k U₁.functionField L₁ :=
      IntermediateField.isScalarTower L₁
    let _baseStageTower₂ : IsScalarTower k U₂.functionField L₂ :=
      IntermediateField.isScalarTower L₂
    let _stageFiniteDimensional₁ : FiniteDimensional U₁.functionField L₁ :=
      (fullConstantDegreeStage k U₁.functionField Ω₁ n).finiteDimensional
    let _stageFiniteDimensional₂ : FiniteDimensional U₂.functionField L₂ :=
      (fullConstantDegreeStage k U₂.functionField Ω₂ n).finiteDimensional
    let sourceModulus₁ : FunctionField.RayClass.Modulus k U₁.functionField :=
      openSourceBoundaryModulus c₁ j₁
    let sourceModulus₂ : FunctionField.RayClass.Modulus k U₂.functionField :=
      openSourceBoundaryModulus c₂ j₂
    let stageModulus₁ : FunctionField.RayClass.Modulus k L₁ :=
      reindexAlongPlaces L₁ sourceModulus₁
    let stageModulus₂ : FunctionField.RayClass.Modulus k L₂ :=
      reindexAlongPlaces L₂ sourceModulus₂
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsScalarTower k E L₁ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsScalarTower k E L₂ :=
      constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsDominant p₁ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsDominant p₂ :=
      constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
    let _ : IsPreimmersion p₁ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
    let _ : IsPreimmersion p₂ :=
      constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
    ∀ [Algebra (RatFunc k) L₁] [IsScalarTower k (RatFunc k) L₁] [FunctionField k L₁]
      [Algebra (RatFunc E) L₁] [IsScalarTower E (RatFunc E) L₁] [FunctionField E L₁]
      [HasPrincipalDivisors k L₁] [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc k) L₂] [IsScalarTower k (RatFunc k) L₂] [FunctionField k L₂]
      [Algebra (RatFunc E) L₂] [IsScalarTower E (RatFunc E) L₂] [FunctionField E L₂]
      [HasPrincipalDivisors k L₂] [HasPrincipalDivisors E L₂],
    ∀ (g : localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁),
    rayAbelianDegree stageModulus₂ (γ g) = rayAbelianDegree stageModulus₁ g := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
  let stageMarked := eN
  let stageMarking := heN
  intro firstBaseAlgebra firstClosureAlgebra firstClosureTower secondBaseAlgebra
    secondClosureAlgebra secondClosureTower baseStageTower₁ baseStageTower₂
    stageFiniteDimensional₁ stageFiniteDimensional₂
    sourceModulus₁ sourceModulus₂ stageModulus₁ stageModulus₂
    firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower firstStageSourceDominant
    secondStageSourceDominant firstStageSourcePreimmersion secondStageSourcePreimmersion _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ g
  have hdegree := genericMarkedRayEquivOfSigma_degree_of_structure_eq
    E κ cE₁ cE₂ jE₁ jE₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq
    rE₁ rE₂ hrE₁ hrE₂ stageMarked stageMarking hhyperE₁ hhyperE₂ (boundaryRay₁ g)
  calc
    rayAbelianDegree stageModulus₂ (γ g) = rayAbelianDegree mE₂ (boundaryRay₂ (γ g)) :=
      (constantStageBoundaryRayEquiv_degree k κ Ω₂ c₂ j₂ n (γ g)).symm
    _ = rayAbelianDegree mE₂ (γE (boundaryRay₁ g)) :=
      congrArg (rayAbelianDegree mE₂)
        (constantStageRayEquiv_comparison k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
          sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ g)
    _ = rayAbelianDegree mE₁ (boundaryRay₁ g) := hdegree
    _ = rayAbelianDegree stageModulus₁ g := constantStageBoundaryRayEquiv_degree k κ Ω₁ c₁ j₁ n g

end AnabelianGeometry.FiniteField.ArithmeticSection
