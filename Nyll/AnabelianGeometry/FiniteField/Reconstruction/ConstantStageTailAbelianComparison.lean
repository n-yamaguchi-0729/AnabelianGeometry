/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenus
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFieldRange
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedCoordinates
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageReconstructedFunction
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinBoundaryStages
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricConstantArtinKernels
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricConstantExtension
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayReconstruction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageFullAbelianComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayConstruction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricClosureIsomorphism
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.GeometricArtinKernel
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.Morphisms.GeometricallyIrreducibleConnected

/-!
# The retained geometric reconstruction determines every constant-tail abelian map

The actual geometric field isomorphism has one specified extension to the
original native closures. Every retained good-stage coefficient formula
belongs to this same extension. The full stage comparison then identifies
all actual arithmetic constant-subgroup abelian maps with the restrictions
of one original scheme-induced first map. All those comparisons are proved
from the retained functions and their actual source geometry.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve TopologicalSpace
open FunctionField FunctionField.RayClass LocalClassFieldTheory
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

open ConstantStageRayData

attribute [local instance]
  stageRatFuncAlgebra
  stageRatFuncTower
  stageFunctionField
  stagePrincipalDivisors

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

local instance geometricallyIntegralConnected
    {K : Type} [Field K] {X : Scheme}
    (f : X ⟶ Spec (.of K)) [GeometricallyIntegral f] : GeometricallyConnected f := by
  constructor
  intro L instL v Z fst snd h
  have : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral v fst snd h
  infer_instance

variable (k κ : Type) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsNormalIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]

local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField

attribute [local instance]
  constantStageRayReconstruction_firstOpenGeometricallyIntegral
  constantStageRayReconstruction_secondOpenGeometricallyIntegral

variable [Algebra (RatFunc k) U₁.functionField]
  [firstOriginalRatFuncTower :
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₁.functionField] [FunctionField k U₁.functionField]
  [Algebra (RatFunc k) U₂.functionField]
  [secondOriginalRatFuncTower :
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₂.functionField] [FunctionField k U₂.functionField]

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
variable (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

local notation "I" => GeometricArtinIndex k K₁ Ω₁
local notation "πtail₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "πtail₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)

/-- The full abelian comparison on the retained constant-stage tail. -/
def constantStageTailAbelianComparisonStatement : Prop :=
    let _ : IsLocallyNoetherian X₁ :=
      LocallyOfFiniteType.isLocallyNoetherian c₁
    let _ : IsLocallyNoetherian X₂ :=
      LocallyOfFiniteType.isLocallyNoetherian c₂
    let _ : IsLocallyNoetherian U₁ :=
      isLocallyNoetherian_of_isOpenImmersion j₁
    let _ : IsLocallyNoetherian U₂ :=
      isLocallyNoetherian_of_isOpenImmersion j₂
    let _ : Algebra k U₁.functionField :=
      (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k U₂.functionField :=
      (j₂ ≫ c₂).functionFieldAlgebra
    let _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let +zeta _ : IsScalarTower k (RatFunc k) K₁ := firstOriginalRatFuncTower
    let +zeta _ : IsScalarTower k (RatFunc k) K₂ := secondOriginalRatFuncTower
    let +zeta _ : GeometricallyConnected (j₁ ≫ c₁) := geometricallyIntegralConnected _
    let +zeta _ : GeometricallyConnected (j₂ ≫ c₂) := geometricallyIntegralConnected _
    let original₁ := πtail₁
    let original₂ := πtail₂
    let _ : T1Space Gal(κ/k) := @T2Space.t1Space _ (krullTopology k κ)
      (krullTopology_t2 (K := k) (L := κ))
    let _ : CompactSpace original₁.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker original₁
    let _ : CompactSpace original₂.toMonoidHom.ker :=
      ProCGroups.ContinuousMonoidHom.compactSpace_ker original₂
    ∀ (e : ArithmeticQuotient sigma original₁.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma original₂.toMonoidHom.ker)
      (he : ∀ z, arithmeticProjection sigma original₂ (e z) =
        arithmeticProjection sigma original₁ z)
      (hhyperbolic₁ : 0 < 2 * (geometricGenus k c₁ : ℤ) - 2 +
        (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
      (hhyperbolic₂ : 0 < 2 * (geometricGenus k c₂ : ℤ) - 2 +
        (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ)),
    let G₁ := geometricConstantExtension k U₁.functionField Ω₁
    let G₂ := geometricConstantExtension k U₂.functionField Ω₂
    let pK₁ := U₁.fromSpecStalk (genericPoint U₁)
    let pK₂ := U₂.fromSpecStalk (genericPoint U₂)
    ∀ (Φ : U₁.functionField ≃+* U₂.functionField)
      (Φinf : G₁ ≃+* G₂)
      (hbase : ∀ x, Φinf (algebraMap U₁.functionField G₁ x) =
        algebraMap U₂.functionField G₂ (Φ x))
      (u : U₁ ≅ U₂)
      (hu : pK₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ pK₂)
      (τ : k ≃+* k)
      (hΦ : ∀ x, Φ (algebraMap k U₁.functionField x) = algebraMap k U₂.functionField (τ x)),
    let a := geometricFieldIsoClosureEquiv k U₁.functionField Ω₁ U₂.functionField Ω₂ Φinf
    let ha := geometricFieldIsoClosureEquiv_base k U₁.functionField Ω₁ U₂.functionField Ω₂
      Φinf Φ hbase
    let eS := schemeIsoFieldSourceFirstEquiv Φ a ha pK₁ pK₂ u hu
      k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hΦ
    let heS := schemeIsoFieldSourceFirstEquiv_over_base Φ a ha pK₁ pK₂ u hu
      k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hΦ
    let eI := firstEquivOfMarked sigma original₁ original₂ e he
    let heI := firstEquivOfMarked_over_base sigma original₁ original₂ e he
    let +zeta targetIndex := geometricArtinIndexOrderIso k K₁ Ω₁ k K₂ Ω₂
    let +zeta E₁ := fun i : I => fullConstantDegreeStage k K₁ Ω₁ i.degree
    let +zeta E₂ := fun i : I => fullConstantDegreeStage k K₂ Ω₂ i.degree
    let +zeta C := fun i : I => (finiteConstantsInClosure k κ i.degree).toIntermediateField
    let firstStageTower : ∀ i : I, IsScalarTower k K₁ (E₁ i) :=
      fun i =>
        letI : Module k Ω₁ := Algebra.toModule
        IntermediateField.isScalarTower (E₁ i).toIntermediateField
    let secondStageTower : ∀ i : I, IsScalarTower k K₂ (E₂ i) :=
      fun i =>
        letI : Module k Ω₂ := Algebra.toModule
        IntermediateField.isScalarTower (E₂ i).toIntermediateField
    let +zeta m₁ := openSourceBoundaryModulus c₁ j₁
    let +zeta m₂ := openSourceBoundaryModulus c₂ j₂
    let firstModulus (i : I) : FunctionField.RayClass.Modulus k (E₁ i) :=
      @reindexAlongPlaces k K₁ (E₁ i)
        inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        (firstStageTower i) (E₁ i).finiteDimensional m₁
    let secondModulus (i : I) : FunctionField.RayClass.Modulus k (E₂ i) :=
      @reindexAlongPlaces k K₂ (E₂ i)
        inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        (secondStageTower i) (E₂ i).finiteDimensional m₂
    let firstModulusNonzero (i : I) (h : m₁ ≠ 0) : firstModulus i ≠ 0 :=
      @reindexAlongPlaces_ne_zero k K₁ (E₁ i)
        inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        (firstStageTower i) (E₁ i).finiteDimensional m₁ h
    let secondModulusNonzero (i : I) (h : m₂ ≠ 0) : secondModulus i ≠ 0 :=
      @reindexAlongPlaces_ne_zero k K₂ (E₂ i)
        inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        (secondStageTower i) (E₂ i).finiteDimensional m₂ h
    let inc₁ := fun i : I => fullConstantStageGeometricInclusion k K₁ Ω₁ i.degree
    let inc₂ := fun i : I => fullConstantStageGeometricInclusion k K₂ Ω₂ (targetIndex i).degree
    let _ : ∀ i : I, Finite (C i) :=
      fun i =>
        finite_finiteConstantsInClosure k κ i.degree
    let _ : ∀ i : I, Algebra (C i) (E₁ i) :=
      fun i =>
        constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) i.degree
    let _ : ∀ i : I, Algebra (C i) (E₂ i) :=
      fun i =>
        constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) i.degree
    let _ : ∀ i : I, IsScalarTower k (C i) (E₁ i) :=
      fun i =>
        constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) i.degree
    let _ : ∀ i : I, IsScalarTower k (C i) (E₂ i) :=
      fun i =>
        constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) i.degree
    ∀ [firstRatFuncAlgebras : ∀ i : I, Algebra (RatFunc (C i)) (E₁ i)]
      [firstRatFuncTowers : ∀ i : I, IsScalarTower (C i) (RatFunc (C i)) (E₁ i)]
      [firstFunctionFields : ∀ i : I, FunctionField (C i) (E₁ i)]
      [firstDivisors : ∀ i : I, HasPrincipalDivisors (C i) (E₁ i)]
      [secondRatFuncAlgebras : ∀ i : I, Algebra (RatFunc (C i)) (E₂ i)]
      [secondRatFuncTowers : ∀ i : I, IsScalarTower (C i) (RatFunc (C i)) (E₂ i)]
      [secondFunctionFields : ∀ i : I, FunctionField (C i) (E₂ i)]
      [secondDivisors : ∀ i : I, HasPrincipalDivisors (C i) (E₂ i)],
    let native₁ := fun i : I => native k Ω₁ c₁ j₁ i.degree
    let native₂ := fun i : I => native k Ω₂ c₂ j₂ i.degree
    let constantPresentation₁ (i : I) : RayFunctionFieldData (C i) (E₁ i) :=
      { ratFuncAlgebra := firstRatFuncAlgebras i
        ratFuncTower := firstRatFuncTowers i
        functionField := firstFunctionFields i
        principalDivisors := firstDivisors i }
    let constantPresentation₂ (i : I) : RayFunctionFieldData (C i) (E₂ i) :=
      { ratFuncAlgebra := secondRatFuncAlgebras i
        ratFuncTower := secondRatFuncTowers i
        functionField := secondFunctionFields i
        principalDivisors := secondDivisors i }
    let comparisonAt (i : I) : Comparison (native₁ i) (native₂ i) :=
      constantStageRayComparison k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂
        i.degree sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
        (constantPresentation₁ i) (constantPresentation₂ i)
    let reconstruct (i : I)
        (hb₁ : ∀ w : Place k (E₁ i), ∃ z : Place k (E₁ i), z ≠ w ∧ firstModulus i z ≠ 0)
        (hb₂ : ∀ w : Place k (E₂ i), ∃ z : Place k (E₂ i), z ≠ w ∧ secondModulus i z ≠ 0)
        (hz₁ : firstModulus i ≠ 0) (hz₂ : secondModulus i ≠ 0) : E₁ i ≃* E₂ i :=
      (comparisonAt i).reconstructedFunction hb₁ hb₂ hz₁ hz₂
    ∀ (i₀ : I)
    (hb₁ : ∀ i : I, i₀ ≤ i → ∀ w : Place k (E₁ i),
      ∃ z : Place k (E₁ i), z ≠ w ∧ firstModulus i z ≠ 0)
    (hb₂ : ∀ i : I, i₀ ≤ i → ∀ w : Place k (E₂ i),
      ∃ z : Place k (E₂ i), z ≠ w ∧ secondModulus i z ≠ 0)
    (hz₁ : m₁ ≠ 0) (hz₂ : m₂ ≠ 0)
    (_hstages : ∀ (i : I) (hi : i₀ ≤ i), ∃ Φi : E₁ i ≃+* E₂ i,
      Φi.toMulEquiv = reconstruct i (hb₁ i hi) (hb₂ i hi)
        (firstModulusNonzero i hz₁) (secondModulusNonzero i hz₂) ∧
      (∀ x : K₁, Φi (algebraMap K₁ (E₁ i) x) = algebraMap K₂ (E₂ i) (Φ x)) ∧
      ∀ x : E₁ i, Φinf (inc₁ i x) = inc₂ i (Φi x)),
    ∀ (i : I) (_hi : i₀ ≤ i),
      arithmeticPreimageCoverAbelianEquivOfFirst original₁ original₂ eI heI
          (constantDegreeOpenNormal k κ i.degree) =
        arithmeticPreimageCoverAbelianEquivOfFirst original₁ original₂ eS heS
          (constantDegreeOpenNormal k κ i.degree)

/-- Every constant stage in the actual good cofinal tail has the full
arithmetic abelian map induced by the same original scheme isomorphism.
The input is exactly the field and stage data retained by the proved
finite-field existence theorem, without a group-comparison hypothesis. -/
theorem constantStageTailFullAbelianEquiv_eq_scheme :
    constantStageTailAbelianComparisonStatement
      (k := k) (κ := κ)
      (c₁ := c₁) (c₂ := c₂) (j₁ := j₁) (j₂ := j₂)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq) := by
  delta constantStageTailAbelianComparisonStatement
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra secondBaseAlgebra firstClosureBaseAlgebra secondClosureBaseAlgebra
    firstClosureBaseTower secondClosureBaseTower original₁ original₂ _ _ _
    e he hhyperbolic₁ hhyperbolic₂ G₁ G₂ pK₁ pK₂ Φ Φinf hbase u hu τ hΦ a ha eS heS eI heI
    firstStageTower secondStageTower firstModulus secondModulus
    firstModulusNonzero secondModulusNonzero inc₁ inc₂
    _ _ _ _ _ _ _ _ _ _ _ _ _
    native₁ native₂ constantPresentation₁ constantPresentation₂ comparisonAt reconstruct
    i₀ hb₁ hb₂ hz₁ hz₂ hstages i hi
  let : Algebra k K₁ := firstBaseAlgebra
  let : Algebra k K₂ := secondBaseAlgebra
  let : Algebra k Ω₁ := firstClosureBaseAlgebra
  let : Algebra k Ω₂ := secondClosureBaseAlgebra
  let : IsScalarTower k K₁ Ω₁ := firstClosureBaseTower
  let : IsScalarTower k K₂ Ω₂ := secondClosureBaseTower
  obtain ⟨Φi, hΦi, _hΦiBase, hΦiGeometric⟩ := hstages i hi
  have closureCompatibility := geometricFieldIsoClosureEquiv_stage
    k K₁ Ω₁ K₂ Ω₂ Φinf i.degree i.degree Φi hΦiGeometric
  let : Field (native₁ i).carrier := (native₁ i).field
  let : Algebra k (native₁ i).carrier := (native₁ i).baseAlgebra
  let : Field (native₂ i).carrier := (native₂ i).field
  let : Algebra k (native₂ i).carrier := (native₂ i).baseAlgebra
  let +zeta L₁ := (fullConstantDegreeStage k K₁ Ω₁ i.degree).toIntermediateField
  let +zeta L₂ := (fullConstantDegreeStage k K₂ Ω₂ i.degree).toIntermediateField
  let +zeta constantsAtStage := (finiteConstantsInClosure k κ i.degree).toIntermediateField
  let : Algebra (RatFunc k) L₁ := (native₁ i).presentation.ratFuncAlgebra
  let : Algebra (RatFunc k) L₂ := (native₂ i).presentation.ratFuncAlgebra
  have : IsScalarTower k (RatFunc k) L₁ := (native₁ i).presentation.ratFuncTower
  have : IsScalarTower k (RatFunc k) L₂ := (native₂ i).presentation.ratFuncTower
  have : FunctionField k L₁ := (native₁ i).presentation.functionField
  have : FunctionField k L₂ := (native₂ i).presentation.functionField
  have : HasPrincipalDivisors k L₁ := (native₁ i).presentation.principalDivisors
  have : HasPrincipalDivisors k L₂ := (native₂ i).presentation.principalDivisors
  let : Algebra (RatFunc constantsAtStage) L₁ := (constantPresentation₁ i).ratFuncAlgebra
  let : Algebra (RatFunc constantsAtStage) L₂ := (constantPresentation₂ i).ratFuncAlgebra
  have : IsScalarTower constantsAtStage (RatFunc constantsAtStage) L₁ :=
    (constantPresentation₁ i).ratFuncTower
  have : IsScalarTower constantsAtStage (RatFunc constantsAtStage) L₂ :=
    (constantPresentation₂ i).ratFuncTower
  have : FunctionField constantsAtStage L₁ := (constantPresentation₁ i).functionField
  have : FunctionField constantsAtStage L₂ := (constantPresentation₂ i).functionField
  have : HasPrincipalDivisors constantsAtStage L₁ := (constantPresentation₁ i).principalDivisors
  have : HasPrincipalDivisors constantsAtStage L₂ := (constantPresentation₂ i).principalDivisors
  have stageComparison := constantStageFullAbelianEquiv_eq_scheme
    k κ c₁ c₂ j₁ j₂ i.degree sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
    Φ a ha u hu τ hΦ
  have compareWitness := stageComparison (hb₁ i hi) (hb₂ i hi)
    (firstModulusNonzero i hz₁) (secondModulusNonzero i hz₂) Φi
  have reconstructed := compareWitness (by
    dsimp (config := { zetaDelta := true, instances := true }) only
      [reconstruct, Comparison.reconstructedFunction, comparisonAt, constantStageRayComparison,
        constantStageSchemePlaceEquiv, constantStageSchemeRayEquiv, native,
        RayFunctionFieldData.ofFiniteExtension, geometricArtinStageField]
      at hΦi ⊢
    with_reducible exact hΦi)
  have comparison := reconstructed closureCompatibility
  dsimp only [constantStageFullAbelianComparisonConclusion] at comparison
  with_reducible exact comparison

end AnabelianGeometry.FiniteField.ArithmeticSection
