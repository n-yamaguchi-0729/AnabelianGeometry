/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageSchemeAbelianComparison
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.RetainedStageClosureComparison
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure

/-!
# Full abelian equality on every actual good constant subgroup

The same additive stage function has an actual scheme realization and its
full native abelian map equals the recovered stage map. The given single
ambient extension identifies that stage scheme map with the restriction
of the original scheme map. The original constant-cover source equivalences
therefore identify the entire arithmetic subgroup abelian maps, including
all boundary wild directions. No stage abelian comparison is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve TopologicalSpace
open FunctionField FunctionField.RayClass LocalClassFieldTheory
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

attribute [local instance] GeometricallyIrreducible.geometricallyConnected
  constantStageBoundary_openGeometricallyIntegral

/-- Two abelian maps agree when their maps through the same source coordinates agree. -/
private theorem fullAbelianComparison_of_source
    {A B G H : Type*} [Group A] [Group B] [Group G] [Group H]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace H]
    (first : A ≃ₜ* G) (second : B ≃ₜ* H)
    {original scheme : G ≃ₜ* H} {stage realized : A ≃ₜ* B}
    (stageEquality : stage = realized)
    (marked : ∀ b, original (first b) = second (stage b))
    (retained : ∀ b, second (realized b) = scheme (first b)) :
    original = scheme := by
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨b, rfl⟩ := first.surjective z
  exact (marked b).trans
    ((congrArg (fun f : A ≃ₜ* B => second (f b)) stageEquality).trans (retained b))

/-- The canonical native closure algebra, typed once over an abstract field. -/
@[instance_reducible]
private def fullNativeSeparableClosureAlgebra (F : Type) [Field F] :
    Algebra F (SeparableClosure F) :=
  IntermediateField.algebra' (R' := F) (separableClosure F (AlgebraicClosure F))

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

variable [firstOriginalRatFuncAlgebra : Algebra (RatFunc k) U₁.functionField]
  [firstOriginalRatFuncTower :
    let _ : Algebra k U₁.functionField := (j₁ ≫ c₁).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₁.functionField]
  [firstOriginalFunctionField : FunctionField k U₁.functionField]
  [secondOriginalRatFuncAlgebra : Algebra (RatFunc k) U₂.functionField]
  [secondOriginalRatFuncTower :
    let _ : Algebra k U₂.functionField := (j₂ ≫ c₂).functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₂.functionField]
  [secondOriginalFunctionField : FunctionField k U₂.functionField]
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

attribute [local instance]
  finite_finiteConstantsInClosure constantField_specMap_isFiniteEtale
  constantStageConstants_isSepClosure
  constantStageRayReconstruction_constantsFiniteDimensional
  constantStageRayReconstruction_constantsFintype
  constantStageRayReconstruction_firstStageSmooth
  constantStageRayReconstruction_secondStageSmooth
  constantStageRayReconstruction_firstStageGeometricallyIntegral
  constantStageRayReconstruction_secondStageGeometricallyIntegral
  constantStageRayReconstruction_firstStageOpenConnected
  constantStageRayReconstruction_secondStageOpenConnected
  constantStageRayReconstruction_firstStageAffine
  constantStageRayReconstruction_secondStageAffine

local notation "hp₁" => constantStageGenericSource_base k κ Ω₁ c₁ j₁ n
local notation "hp₂" => constantStageGenericSource_base k κ Ω₂ c₂ j₂ n
local notation "vE₁" => genericSourcePlaceEquiv cE₁ jE₁ p₁ hp₁
local notation "vE₂" => genericSourcePlaceEquiv cE₂ jE₂ p₂ hp₂
local notation "mE₁" => genericSourceBoundaryModulus cE₁ jE₁ p₁ hp₁
local notation "mE₂" => genericSourceBoundaryModulus cE₂ jE₂ p₂ hp₂
local notation "m₁" => reindexAlongPlaces L₁ (openSourceBoundaryModulus c₁ j₁)
local notation "m₂" => reindexAlongPlaces L₂ (openSourceBoundaryModulus c₂ j₂)
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "πN₁" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁)) s₁
local notation "πN₂" => arithmeticFundamentalGroupHom E κ
  (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂)) s₂

variable (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

attribute [local instance] constantStageRayReconstruction_constantsCharP

variable
  (e : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))).toMonoidHom.ker)
  (he : ∀ z, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))) (e z) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))) z)
  (hhyperbolic₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "eN" => constantStageMarkedEquiv k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he
local notation "heN" => constantStageMarkedEquiv_over_base
  k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he
local notation "hhyperE₁" => (Iff.mpr (constantCover_hyperbolic_iff k E κ c₁ j₁)) hhyperbolic₁
local notation "hhyperE₂" => (Iff.mpr (constantCover_hyperbolic_iff k E κ c₂ j₂)) hhyperbolic₂

local notation "v" => constantStageRayPlaceEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "γ" => constantStageRayEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "hclosure" => constantStageRayEquiv_localClosure
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "hdegree" => constantStageRayEquiv_degree
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "pK₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "pK₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "G" => constantDegreeOpenNormal k κ n
local notation "T₁" => constantStageSourcePreimageEquiv k κ Ω₁ (j₁ ≫ c₁) n
local notation "T₂" => constantStageSourcePreimageEquiv k κ Ω₂ (j₂ ≫ c₂) n
local notation "eI" => firstEquivOfMarked sigma π₁ π₂ e he
local notation "heI" => firstEquivOfMarked_over_base sigma π₁ π₂ e he

variable (Φ : (U₁.functionField) ≃+* (U₂.functionField)) (a : (SeparableClosure U₁.functionField)
  ≃+* (SeparableClosure U₂.functionField))
  (ha : ∀ x, a (algebraMap (U₁.functionField) (SeparableClosure U₁.functionField) x) = algebraMap
    (U₂.functionField) (SeparableClosure U₂.functionField) (Φ x))
  (u : U₁ ≅ U₂)
  (hu : (U₁.fromSpecStalk (genericPoint U₁)) ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom)
    ≫ (U₂.fromSpecStalk (genericPoint U₂)))
  (τ : k ≃+* k)
  (hΦ :
    let _ : Algebra k U₁.functionField :=
      (j₁ ≫ c₁).functionFieldAlgebra
    let _ : Algebra k U₂.functionField :=
      (j₂ ≫ c₂).functionFieldAlgebra
    ∀ x, Φ (algebraMap k (U₁.functionField) x) = algebraMap k (U₂.functionField) (τ x))

local notation "eS" => schemeIsoFieldSourceFirstEquiv Φ a ha pK₁ pK₂ u hu
  k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
  (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hΦ
local notation "heS" => schemeIsoFieldSourceFirstEquiv_over_base Φ a ha pK₁ pK₂ u hu
  k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
  (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hΦ
local notation "ε₁" => IsSepClosure.equiv L₁ (SeparableClosure L₁) Ω₁
local notation "ε₂" => IsSepClosure.equiv L₂ (SeparableClosure L₂) Ω₂
local notation "aL" => GaloisCohomology.nativeClosureEquivOfSupplied a ε₁ ε₂

/-- The full arithmetic subgroup equality, typed using only the original source data. -/
def constantStageFullAbelianComparisonConclusion : Prop :=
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
    arithmeticPreimageCoverAbelianEquivOfFirst π₁ π₂ eI heI G =
      arithmeticPreimageCoverAbelianEquivOfFirst π₁ π₂ eS heS G

section SuppliedClosures

variable (Ωs Ωt : Type) [Field Ωs] [Field Ωt]
  [Algebra U₁.functionField Ωs] [IsSepClosure U₁.functionField Ωs] [IsSepClosed Ωs]
  [Algebra U₂.functionField Ωt] [IsSepClosure U₂.functionField Ωt] [IsSepClosed Ωt]
  (marked : ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ωs)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ωt)).toMonoidHom.ker)
  (marking : ∀ z, arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
        (U₂.genericExtensionMorphism Ωt)) (marked z) =
    arithmeticProjection sigma
      (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
        (U₁.genericExtensionMorphism Ωs)) z)
  (ambient : Ωs ≃+* Ωt) (conclusion : Prop)

local notation "Ls" =>
  (FiniteGaloisIntermediateField.toIntermediateField
    (fullConstantDegreeStage k U₁.functionField Ωs n))
local notation "Lt" =>
  (FiniteGaloisIntermediateField.toIntermediateField
    (fullConstantDegreeStage k U₂.functionField Ωt n))

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Stage hypotheses over supplied closures, with the requested conclusion left transparent. -/
def constantStageFullAbelianComparisonAtClosures : Prop :=
    let +zeta _ : IsLocallyNoetherian X₁ :=
      LocallyOfFiniteType.isLocallyNoetherian c₁
    let +zeta _ : IsLocallyNoetherian X₂ :=
      LocallyOfFiniteType.isLocallyNoetherian c₂
    let +zeta _ : IsLocallyNoetherian U₁ :=
      isLocallyNoetherian_of_isOpenImmersion j₁
    let +zeta _ : IsLocallyNoetherian U₂ :=
      isLocallyNoetherian_of_isOpenImmersion j₂
    let +zeta _ : Algebra k U₁.functionField :=
      (j₁ ≫ c₁).functionFieldAlgebra
    let +zeta _ : Algebra k U₂.functionField :=
      (j₂ ≫ c₂).functionFieldAlgebra
    let +zeta _ : Algebra k Ωs :=
      ((algebraMap U₁.functionField Ωs).comp (algebraMap k U₁.functionField)).toAlgebra
    let +zeta _ : Algebra k Ωt :=
      ((algebraMap U₂.functionField Ωt).comp (algebraMap k U₂.functionField)).toAlgebra
    let +zeta _ : IsScalarTower k U₁.functionField Ωs :=
      IsScalarTower.of_algebraMap_eq' rfl
    let +zeta _ : IsScalarTower k U₂.functionField Ωt :=
      IsScalarTower.of_algebraMap_eq' rfl
    let +zeta nativeBaseStageTower₁ : IsScalarTower k K₁ Ls :=
      IntermediateField.isScalarTower Ls
    let +zeta nativeBaseStageTower₂ : IsScalarTower k K₂ Lt :=
      IntermediateField.isScalarTower Lt
    let +zeta nativeStageFiniteDimensional₁ : FiniteDimensional K₁ Ls :=
      (fullConstantDegreeStage k K₁ Ωs n).finiteDimensional
    let +zeta nativeStageFiniteDimensional₂ : FiniteDimensional K₂ Lt :=
      (fullConstantDegreeStage k K₂ Ωt n).finiteDimensional
    let +zeta sourceModulus₁ : FunctionField.RayClass.Modulus k K₁ :=
      openSourceBoundaryModulus c₁ j₁
    let +zeta sourceModulus₂ : FunctionField.RayClass.Modulus k K₂ :=
      openSourceBoundaryModulus c₂ j₂
    let +zeta stageModulus₁ : FunctionField.RayClass.Modulus k Ls :=
      reindexAlongPlaces Ls sourceModulus₁
    let +zeta stageModulus₂ : FunctionField.RayClass.Modulus k Lt :=
      reindexAlongPlaces Lt sourceModulus₂
    let +zeta _ : Algebra E Ls :=
      constantDegreeStageConstantAlgebra k κ Ωs (j₁ ≫ c₁) n
    let +zeta _ : Algebra E Lt :=
      constantDegreeStageConstantAlgebra k κ Ωt (j₂ ≫ c₂) n
    let +zeta _ : IsScalarTower k E Ls :=
      constantDegreeStageConstant_isScalarTower k κ Ωs (j₁ ≫ c₁) n
    let +zeta _ : IsScalarTower k E Lt :=
      constantDegreeStageConstant_isScalarTower k κ Ωt (j₂ ≫ c₂) n
    ∀ [Algebra (RatFunc k) Ls] [IsScalarTower k (RatFunc k) Ls] [FunctionField k Ls]
      [Algebra (RatFunc E) Ls] [IsScalarTower E (RatFunc E) Ls] [FunctionField E Ls]
      [HasPrincipalDivisors k Ls] [HasPrincipalDivisors E Ls]
      [Algebra (RatFunc k) Lt] [IsScalarTower k (RatFunc k) Lt] [FunctionField k Lt]
      [Algebra (RatFunc E) Lt] [IsScalarTower E (RatFunc E) Lt] [FunctionField E Lt]
      [HasPrincipalDivisors k Lt] [HasPrincipalDivisors E Lt],
    let +zeta stagePlaces : Place k Ls ≃ Place k Lt :=
      constantStageSchemePlaceEquiv
        (k := k) (κ := κ) («Ω₁» := Ωs) («Ω₂» := Ωt) (c₁ := c₁) (c₂ := c₂)
        (j₁ := j₁) (j₂ := j₂) (n := n)
        (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
        (firstOriginalFunctionField := firstOriginalFunctionField)
        (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
        (secondOriginalFunctionField := secondOriginalFunctionField)
        (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
        (e := marked) (he := marking) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    let +zeta stageRay :
        (localAbsoluteAbelianProfinite Ls ⧸ artinRaySubgroup stageModulus₁) ≃*
          (localAbsoluteAbelianProfinite Lt ⧸ artinRaySubgroup stageModulus₂) :=
      constantStageSchemeRayEquiv
        (k := k) (κ := κ) («Ω₁» := Ωs) («Ω₂» := Ωt) (c₁ := c₁) (c₂ := c₂)
        (j₁ := j₁) (j₂ := j₂) (n := n)
        (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
        (firstOriginalFunctionField := firstOriginalFunctionField)
        (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
        (secondOriginalFunctionField := secondOriginalFunctionField)
        (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
        (e := marked) (he := marking) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    let +zeta stageClosure : ∀ (w : Place k Ls)
        (g : localAbsoluteAbelianProfinite Ls ⧸ artinRaySubgroup stageModulus₁),
        g ∈ (localRayAbsoluteArtin stageModulus₁ w).range.topologicalClosure ↔
          stageRay g ∈
            (localRayAbsoluteArtin stageModulus₂ (stagePlaces w)).range.topologicalClosure := by
      have suppliedClosure := constantStageRayEquiv_localClosure
        k κ Ωs Ωt c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq marked marking
        hhyperbolic₁ hhyperbolic₂
      dsimp (config := { zetaDelta := true, instances := true }) only
        [stagePlaces, stageRay, constantStageSchemePlaceEquiv,
          constantStageSchemeRayEquiv,
          ConstantStageRayData.LocalClosureOfFields] at suppliedClosure ⊢
      with_reducible exact suppliedClosure
    let +zeta stageDegree := constantStageSchemeRayDegree
      (k := k) (κ := κ) («Ω₁» := Ωs) («Ω₂» := Ωt) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := marked) (he := marking) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    ∀ (hb₁ : ∀ w : Place k Ls, ∃ z : Place k Ls, z ≠ w ∧ stageModulus₁ z ≠ 0)
    (hb₂ : ∀ w : Place k Lt, ∃ z : Place k Lt, z ≠ w ∧ stageModulus₂ z ≠ 0)
    (hz₁ : stageModulus₁ ≠ 0) (hz₂ : stageModulus₂ ≠ 0)
    (ΦL : Ls ≃+* Lt)
    (hΦL : ΦL.toMulEquiv = reconstructedRayFunction
      (k₁ := k) («K₁» := Ls) (k₂ := k) («K₂» := Lt)
      stageModulus₁ stageModulus₂ stagePlaces stageRay stageClosure stageDegree
      hb₁ hb₂ hz₁ hz₂)
    (hL : ∀ x, ambient (algebraMap Ls Ωs x) = algebraMap Lt Ωt (ΦL x)),
    conclusion

end SuppliedClosures

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original full arithmetic abelian comparison with canonical separable closures. -/
def constantStageFullAbelianComparisonStatement : Prop :=
  constantStageFullAbelianComparisonAtClosures
    (k := k) (κ := κ) (Ωs := Ω₁) (Ωt := Ω₂)
    (c₁ := c₁) (c₂ := c₂) (j₁ := j₁) (j₂ := j₂) (n := n)
    (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
    (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
    (firstOriginalFunctionField := firstOriginalFunctionField)
    (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
    (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
    (secondOriginalFunctionField := secondOriginalFunctionField)
    (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
    (marked := e) (marking := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    (ambient := a)
    (conclusion := constantStageFullAbelianComparisonConclusion
      (k := k) (κ := κ) (c₁ := c₁) (c₂ := c₂) (j₁ := j₁) (j₂ := j₂) (n := n)
      (sigma := sigma) (e := e) (he := he)
      (Φ := Φ) (a := a) (ha := ha) (u := u) (hu := hu) (τ := τ) (hΦ := hΦ))

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- At every good original constant stage, the full arithmetic subgroup
abelian maps extracted from the original marked input and from the same
original scheme isomorphism agree. All stage comparison data are derived
from the retained reconstructed function and its single ambient extension. -/
theorem constantStageFullAbelianEquiv_eq_scheme :
    constantStageFullAbelianComparisonStatement
      (k := k) (κ := κ) (c₁ := c₁) (c₂ := c₂) (j₁ := j₁) (j₂ := j₂) (n := n)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
      (Φ := Φ) (a := a) (ha := ha) (u := u) (hu := hu) (τ := τ) (hΦ := hΦ) := by
  delta constantStageFullAbelianComparisonStatement
  delta constantStageFullAbelianComparisonAtClosures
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
  let nativeBaseStageTower₁ : IsScalarTower k K₁ L₁ :=
    IsScalarTower.of_algebraMap_eq' rfl
  let nativeBaseStageTower₂ : IsScalarTower k K₂ L₂ :=
    IsScalarTower.of_algebraMap_eq' rfl
  let nativeStageFiniteDimensional₁ : FiniteDimensional K₁ L₁ :=
    (fullConstantDegreeStage k K₁ Ω₁ n).finiteDimensional
  let nativeStageFiniteDimensional₂ : FiniteDimensional K₂ L₂ :=
    (fullConstantDegreeStage k K₂ Ω₂ n).finiteDimensional
  let _ : Algebra E L₁ :=
    constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
  let _ : Algebra E L₂ :=
    constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
  let _ : IsScalarTower k E L₁ :=
    constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
  let _ : IsScalarTower k E L₂ :=
    constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
  intro firstStageRatFuncAlgebra firstStageRatFuncTower firstStageFunctionField
    firstConstantRatFuncAlgebra firstConstantRatFuncTower firstConstantFunctionField
    firstStagePrincipalDivisors firstConstantPrincipalDivisors secondStageRatFuncAlgebra
    secondStageRatFuncTower secondStageFunctionField secondConstantRatFuncAlgebra
    secondConstantRatFuncTower secondConstantFunctionField secondStagePrincipalDivisors
    secondConstantPrincipalDivisors hb₁ hb₂ hz₁ hz₂ ΦL hΦL hL
  dsimp only [constantStageFullAbelianComparisonConclusion]
  let _ : IsDominant p₁ :=
    constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
  let _ : IsDominant p₂ :=
    constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
  let _ : IsPreimmersion p₁ :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
  let _ : IsPreimmersion p₂ :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
  let _ : IsSepClosure L₁ Ω₁ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K₁ L₁ Ω₁⟩
  let _ : IsSepClosure L₂ Ω₂ :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K₂ L₂ Ω₂⟩
  let nativeClosureAlgebra₁ := fullNativeSeparableClosureAlgebra L₁
  let nativeClosureAlgebra₂ := fullNativeSeparableClosureAlgebra L₂
  let haL := GaloisCohomology.nativeClosureEquivOfSupplied_algebraMap ΦL a ε₁ ε₂ hL
  obtain ⟨τL, hτL, eCL, uL, heCL, hclosedL, hopenL, hsourceL, habelian⟩ :=
    exists_constantStageSchemeIso_with_abelian
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
      hb₁ hb₂ hz₁ hz₂ ΦL hΦL aL haL
  exact fullAbelianComparison_of_source
    (TopologicalAbelianization.congr T₁) (TopologicalAbelianization.congr T₂) habelian
    (fun b => (constantStageMarkedEquiv_abelian
      k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he b).symm)
    (fun b => retainedConstantStageSchemeGroup_abelian
      k κ (j₁ ≫ c₁) (j₂ ≫ c₂) n Φ a ha u hu ΦL hL uL hsourceL τ hΦ b)

end AnabelianGeometry.FiniteField.ArithmeticSection
