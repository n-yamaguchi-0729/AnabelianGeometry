/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantStageMarkedCoordinates
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.GeometricClosureIsomorphism
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FieldIsomorphismTower
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality
public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConstantBaseChangeCompactification
public import Nyll.ProCGroups.Abelian.FirstCoverCovariance
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.EtaleFundamentalGroups.Pi1.FiniteEtale.GaloisCategory
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Logic.Function.Basic

/-!
# Every retained native stage belongs to the same original scheme map

The geometric reconstruction supplies one ambient closure isomorphism.
Native coordinates at each stage are its actual transport through the
specified closure comparisons. The original source Galois squares then
identify the stage scheme map with the restriction of the original scheme
map on the actual arithmetic inverse-image subgroup.

The final abelian square is consequently the one extracted from the same
original scheme-induced first map. No comparison between independently
selected closure maps or scheme-cover commutativity is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open FunctionField GaloisCohomology ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField.ArithmeticSection

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

/-- A square on representatives gives the induced abelian square at that representative. -/
private theorem abelianSquare_mk_of_representative
    {X : Type*} {Y : Type*} {A : Type*} {B : Type*}
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (stage : X ≃ₜ* Y) (first : X ≃ₜ* A) (second : Y ≃ₜ* B)
    (cover : TopologicalAbelianization A → TopologicalAbelianization B) (x : X)
    (h : cover (TopologicalAbelianization.mk A (first x)) =
      TopologicalAbelianization.mk B (second (stage x))) :
    TopologicalAbelianization.congr second
      (TopologicalAbelianization.congr stage (TopologicalAbelianization.mk X x)) =
      cover (TopologicalAbelianization.congr first (TopologicalAbelianization.mk X x)) := by
  calc
    _ = TopologicalAbelianization.congr second
        (TopologicalAbelianization.mk Y (stage x)) :=
      congrArg (TopologicalAbelianization.congr second)
        (TopologicalAbelianization.congr_apply_mk stage x)
    _ = TopologicalAbelianization.mk B (second (stage x)) :=
      TopologicalAbelianization.congr_apply_mk second (stage x)
    _ = cover (TopologicalAbelianization.mk A (first x)) := h.symm
    _ = _ := (congrArg cover (TopologicalAbelianization.congr_apply_mk first x)).symm

section OriginalSource

variable (k κ Ω : Type) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U]
  [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
  (f : U ⟶ Spec (.of k)) [GeometricallyConnected f] [GeometricallyIntegral f]

variable [Algebra (RatFunc k) U.functionField]
  [let _ : Algebra k U.functionField := f.functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U.functionField] [FunctionField k U.functionField]
  (n : ℕ) [NeZero n]

local notation "K" => U.functionField
local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K Ω n))
local notation "W" => (CategoryTheory.Functor.obj (pullback f)) (originalConstantFieldCover k E)
local notation "pL" => constantDegreeStageGenericSource k κ Ω f n
local notation "pK" => U.fromSpecStalk (genericPoint U)
local notation "eΩ" => IsSepClosure.equiv L (SeparableClosure L) Ω

private local instance constantsFiniteDimensional : FiniteDimensional k E :=
  (finiteConstantsInClosure k κ n).finiteDimensional
private local instance constantsSpecEtale :
    IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
  constantField_specMap_isFiniteEtale k E

/-- The actual native stage subgroup inclusion retains the original
ambient automorphism, transported through its specified native closure. -/
theorem constantStageSourcePreimageEquiv_galois :
    let _ : Algebra k K := f.functionFieldAlgebra
    let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    let _ : IsScalarTower k K Ω := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L Ω :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    ∀ σ : Gal(SeparableClosure L/L),
    (constantStageSourcePreimageEquiv k κ Ω f n
      (fieldSourceAbsoluteGaloisHom L (SeparableClosure L) pL σ)).val =
        fieldSourceAbsoluteGaloisHom K Ω pK ((AlgEquiv.autCongr eΩ σ).restrictScalars K) := by
  intro baseAlgebra closureAlgebra closureTower stageClosure σ
  change (constantStageSuppliedSourcePreimageEquiv k κ Ω f n
    (fieldSourceClosureGroupEquiv pL eΩ
      (fieldSourceAbsoluteGaloisHom L (SeparableClosure L) pL σ))).val = _
  rw [fieldSourceClosureGroupEquiv_galois, constantStageSuppliedSourcePreimageEquiv_coe]
  have pointTransport {x y : Spec (.of Ω) ⟶ U} (h : x = y) (a : π₁ᵉᵗ(x)) :
      CategoryTheory.PreGaloisCategory.continuousConjAut
        (eqToIso (congrArg fiber h)) a = h ▸ a := by
    subst y
    rfl
  have pointEvaluation :=
    pointedFundamentalGroupHom_apply (W).hom (ξ L Ω ≫ pL)
      (U.genericExtensionMorphism Ω)
      (constantDegreeStageGenericSource_extension_comp k κ Ω f n)
      (fieldSourceAbsoluteGaloisHom L Ω pL (AlgEquiv.autCongr eΩ σ))
  have sourceNaturality :=
    fieldSourceAbsoluteGaloisHom_naturality K L Ω (X := U) (Y := (W).left)
      (W).hom pL pK (constantDegreeStageGenericSource_extension_comp k κ Ω f n)
      (AlgEquiv.autCongr eΩ σ)
  have conjugationTransport :=
    pointTransport (constantDegreeStageGenericSource_extension_comp k κ Ω f n)
      (fundamentalGroupHom (W).hom (ξ L Ω ≫ pL)
        (fieldSourceAbsoluteGaloisHom L Ω pL (AlgEquiv.autCongr eΩ σ)))
  exact pointEvaluation.trans (conjugationTransport.symm.trans sourceNaturality)

end OriginalSource

section SchemeStages

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ]
  {U₁ U₂ : Scheme}
  [IsIntegral U₁] [IsNormalIntegral U₁] [IsLocallyNoetherian U₁]
  [IsIntegral U₂] [IsNormalIntegral U₂] [IsLocallyNoetherian U₂]
  (f₁ : U₁ ⟶ Spec (.of k)) (f₂ : U₂ ⟶ Spec (.of k))
  [GeometricallyConnected f₁] [GeometricallyIntegral f₁]
  [GeometricallyConnected f₂] [GeometricallyIntegral f₂]

local notation "K₁" => U₁.functionField
local notation "K₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure K₁
local notation "Ω₂" => SeparableClosure K₂
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)

variable [Algebra (RatFunc k) U₁.functionField]
  [let _ : Algebra k U₁.functionField := f₁.functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₁.functionField] [FunctionField k U₁.functionField]
  [Algebra (RatFunc k) U₂.functionField]
  [let _ : Algebra k U₂.functionField := f₂.functionFieldAlgebra;
    IsScalarTower k (RatFunc k) U₂.functionField] [FunctionField k U₂.functionField]
  (n : ℕ) [NeZero n]

local notation "E" =>
  (FiniteGaloisIntermediateField.toIntermediateField (finiteConstantsInClosure k κ n))
local notation "L₁" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K₁ Ω₁ n))
local notation "L₂" =>
  (FiniteGaloisIntermediateField.toIntermediateField (fullConstantDegreeStage k K₂ Ω₂ n))
local notation "W₁" => (CategoryTheory.Functor.obj (pullback f₁)) (originalConstantFieldCover k E)
local notation "W₂" => (CategoryTheory.Functor.obj (pullback f₂)) (originalConstantFieldCover k E)
local notation "q₁" => constantDegreeStageGenericSource k κ Ω₁ f₁ n
local notation "q₂" => constantDegreeStageGenericSource k κ Ω₂ f₂ n
local notation "s₁" => ξ L₁ (SeparableClosure L₁) ≫ q₁
local notation "s₂" => ξ L₂ (SeparableClosure L₂) ≫ q₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ f₁ (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ f₂ (U₂.genericExtensionMorphism Ω₂)
local notation "G" => constantDegreeOpenNormal k κ n
local notation "H₁" =>
  (OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup (arithmeticPreimageCover π₁ G)))
local notation "H₂" =>
  (OpenSubgroup.toSubgroup (OpenNormalSubgroup.toOpenSubgroup (arithmeticPreimageCover π₂ G)))
local notation "T₁" => constantStageSourcePreimageEquiv k κ Ω₁ f₁ n
local notation "T₂" => constantStageSourcePreimageEquiv k κ Ω₂ f₂ n

private local instance stageConstantsFiniteDimensional : FiniteDimensional k E :=
  (finiteConstantsInClosure k κ n).finiteDimensional
private local instance stageConstantsSpecEtale :
    IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E))) :=
  constantField_specMap_isFiniteEtale k E

private local instance firstStageSourceDominant : IsDominant q₁ :=
  constantDegreeStageGenericSource_isDominant k κ Ω₁ f₁ n
private local instance firstStageSourcePreimmersion : IsPreimmersion q₁ :=
  constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ f₁ n
private local instance secondStageSourceDominant : IsDominant q₂ :=
  constantDegreeStageGenericSource_isDominant k κ Ω₂ f₂ n
private local instance secondStageSourcePreimmersion : IsPreimmersion q₂ :=
  constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ f₂ n

variable (Φ : U₁.functionField ≃+* U₂.functionField)
  (a : SeparableClosure U₁.functionField ≃+* SeparableClosure U₂.functionField)
  (ha : ∀ x, a (algebraMap U₁.functionField (SeparableClosure U₁.functionField) x) =
    algebraMap U₂.functionField (SeparableClosure U₂.functionField) (Φ x))
  (u : U₁ ≅ U₂)
  (hu : U₁.fromSpecStalk (genericPoint U₁) ≫ u.hom =
    Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ U₂.fromSpecStalk (genericPoint U₂))

local notation "eΩ₁" => IsSepClosure.equiv L₁ (SeparableClosure L₁) Ω₁
local notation "eΩ₂" => IsSepClosure.equiv L₂ (SeparableClosure L₂) Ω₂
local notation "aL" => nativeClosureEquivOfSupplied a eΩ₁ eΩ₂
local notation "S" => schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hu

/-- Every element of the actual native stage group has the same
original subgroup image under the stage scheme map and the original
scheme map. The proof uses original source surjectivity and literal
ambient Galois conjugation, with no assumed scheme-cover square. -/
theorem retainedConstantStageSchemeGroup_source :
    let +zeta _ : Algebra k K₁ := f₁.functionFieldAlgebra
    let +zeta _ : Algebra k Ω₁ := ((algebraMap K₁ Ω₁).comp (algebraMap k K₁)).toAlgebra
    let +zeta _ : IsScalarTower k K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let +zeta _ : Algebra k K₂ := f₂.functionFieldAlgebra
    let +zeta _ : Algebra k Ω₂ := ((algebraMap K₂ Ω₂).comp (algebraMap k K₂)).toAlgebra
    let +zeta _ : IsScalarTower k K₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L₁ Ω₁ :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K₁ L₁ Ω₁⟩
    let _ : IsSepClosure L₂ Ω₂ :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K₂ L₂ Ω₂⟩
    let _ : Algebra L₁ (SeparableClosure L₁) :=
      IntermediateField.algebra' (R' := L₁) (separableClosure L₁ (AlgebraicClosure L₁))
    let _ : Algebra L₂ (SeparableClosure L₂) :=
      IntermediateField.algebra' (R' := L₂) (separableClosure L₂ (AlgebraicClosure L₂))
    ∀ (ΦL : L₁ ≃+* L₂)
      (hL : ∀ x, a (algebraMap L₁ Ω₁ x) = algebraMap L₂ Ω₂ (ΦL x))
      (uL : (W₁).left ≅ (W₂).left)
      (huL : q₁ ≫ uL.hom = Spec.map (CommRingCat.ofHom ΦL.symm.toRingHom) ≫ q₂),
    let firstClosureComparison := eΩ₁
    let secondClosureComparison := eΩ₂
    let stageClosureEquiv :=
      nativeClosureEquivOfSupplied a firstClosureComparison secondClosureComparison
    let stageClosureCompatibility := nativeClosureEquivOfSupplied_algebraMap
      ΦL a firstClosureComparison secondClosureComparison hL
    let stageSchemeEquiv := schemeIsoFieldSourceGroupEquiv ΦL
      stageClosureEquiv stageClosureCompatibility q₁ q₂ uL huL
    ∀ (g : π₁ᵉᵗ(s₁)),
    (T₂ (stageSchemeEquiv g)).val = S (T₁ g).val := by
  intro firstStage secondStage firstNativeAlgebra secondNativeAlgebra ΦL hL uL huL
    firstClosureComparison secondClosureComparison stageClosureEquiv
    stageClosureCompatibility stageSchemeEquiv
  let : Algebra k K₁ := f₁.functionFieldAlgebra
  let : Algebra k Ω₁ := ((algebraMap K₁ Ω₁).comp (algebraMap k K₁)).toAlgebra
  have : IsScalarTower k K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k K₂ := f₂.functionFieldAlgebra
  let : Algebra k Ω₂ := ((algebraMap K₂ Ω₂).comp (algebraMap k K₂)).toAlgebra
  have : IsScalarTower k K₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
  let stageGaloisEquiv :=
    nativeFieldIsoGaloisEquiv ΦL stageClosureEquiv stageClosureCompatibility
  have nativeSourceSurjective :=
    fieldSourceAbsoluteGaloisHom_surjective L₁ (SeparableClosure L₁) q₁
  refine nativeSourceSurjective.forall.mpr ?_
  intro σ
  have stageSchemeCoordinate := schemeIsoFieldSourceGroupEquiv_galois ΦL
    stageClosureEquiv stageClosureCompatibility q₁ q₂ uL huL σ
  have stageSubgroupCoordinate := congrArg
    (fun γ : π₁ᵉᵗ(s₂) => (T₂ γ).val) stageSchemeCoordinate
  have secondCoordinate := constantStageSourcePreimageEquiv_galois k κ Ω₂ f₂ n
    (stageGaloisEquiv σ)
  have firstCoordinate := constantStageSourcePreimageEquiv_galois k κ Ω₁ f₁ n σ
  have originalSchemeCoordinate := schemeIsoFieldSourceGroupEquiv_galois
    Φ a ha p₁ p₂ u hu ((AlgEquiv.autCongr firstClosureComparison σ).restrictScalars K₁)
  have towerCoordinate :=
    nativeFieldIsoGaloisEquiv_restrict_via_supplied
      Φ a ha ΦL firstClosureComparison secondClosureComparison hL σ
  have ambientCoordinate := congrArg (fieldSourceAbsoluteGaloisHom K₂ Ω₂ p₂) towerCoordinate
  have originalSubgroupCoordinate := congrArg S firstCoordinate
  have stageCoordinate := stageSubgroupCoordinate.trans secondCoordinate
  have stageAmbientCoordinate := stageCoordinate.trans ambientCoordinate
  have originalCoordinate := originalSubgroupCoordinate.trans originalSchemeCoordinate
  have result := stageAmbientCoordinate.trans originalCoordinate.symm
  with_reducible exact result

variable [IsAlgClosed κ]

local notation "hp₁" => AlgebraicCurve.fromSpecStalk_genericPoint_comp_base f₁
local notation "hp₂" => AlgebraicCurve.fromSpecStalk_genericPoint_comp_base f₂

/-- The full native stage abelian map is exactly the map on the actual
original arithmetic inverse-image subgroup extracted from the same
original scheme-induced first map. -/
theorem retainedConstantStageSchemeGroup_abelian :
    let _ : Algebra k K₁ := f₁.functionFieldAlgebra
    let _ : Algebra k Ω₁ := ((algebraMap K₁ Ω₁).comp (algebraMap k K₁)).toAlgebra
    let _ : IsScalarTower k K₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k K₂ := f₂.functionFieldAlgebra
    let _ : Algebra k Ω₂ := ((algebraMap K₂ Ω₂).comp (algebraMap k K₂)).toAlgebra
    let _ : IsScalarTower k K₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    let _ : IsSepClosure L₁ Ω₁ :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K₁ L₁ Ω₁⟩
    let _ : IsSepClosure L₂ Ω₂ :=
      ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable K₂ L₂ Ω₂⟩
    let _ : Algebra L₁ (SeparableClosure L₁) :=
      IntermediateField.algebra' (R' := L₁) (separableClosure L₁ (AlgebraicClosure L₁))
    let _ : Algebra L₂ (SeparableClosure L₂) :=
      IntermediateField.algebra' (R' := L₂) (separableClosure L₂ (AlgebraicClosure L₂))
    ∀ (ΦL : L₁ ≃+* L₂)
      (hL : ∀ x, a (algebraMap L₁ Ω₁ x) = algebraMap L₂ Ω₂ (ΦL x))
      (uL : (W₁).left ≅ (W₂).left)
      (huL : q₁ ≫ uL.hom = Spec.map (CommRingCat.ofHom ΦL.symm.toRingHom) ≫ q₂),
    let firstClosureComparison := eΩ₁
    let secondClosureComparison := eΩ₂
    let stageClosureEquiv :=
      nativeClosureEquivOfSupplied a firstClosureComparison secondClosureComparison
    let stageClosureCompatibility := nativeClosureEquivOfSupplied_algebraMap
      ΦL a firstClosureComparison secondClosureComparison hL
    let stageSchemeEquiv := schemeIsoFieldSourceGroupEquiv ΦL
      stageClosureEquiv stageClosureCompatibility q₁ q₂ uL huL
    ∀ (τ : k ≃+* k)
      (hΦ : ∀ c, Φ (algebraMap k K₁ c) = algebraMap k K₂ (τ c))
      (b : TopologicalAbelianization π₁ᵉᵗ(s₁)),
    TopologicalAbelianization.congr T₂
      (TopologicalAbelianization.congr stageSchemeEquiv b) =
      arithmeticPreimageCoverAbelianEquivOfFirst π₁ π₂
        (schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u hu k κ f₁ f₂ hp₁ hp₂ τ hΦ)
        (schemeIsoFieldSourceFirstEquiv_over_base Φ a ha p₁ p₂ u hu k κ f₁ f₂ hp₁ hp₂ τ hΦ)
        G (TopologicalAbelianization.congr T₁ b) := by
  intro firstBase firstClosure firstTower secondBase secondClosure secondTower
    firstStage secondStage firstNativeAlgebra secondNativeAlgebra ΦL hL uL huL
    firstClosureComparison secondClosureComparison stageClosureEquiv
    stageClosureCompatibility stageSchemeEquiv τ hΦ
  have nativeAbelianSurjective := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(s₁)
  refine nativeAbelianSurjective.forall.mpr ?_
  intro g
  have subgroupCoordinate :=
    retainedConstantStageSchemeGroup_source k κ f₁ f₂ n Φ a ha u hu ΦL hL uL huL g
  have firstRepresentative := schemeIsoFieldSourceFirstEquiv_mk
    Φ a ha p₁ p₂ u hu k κ f₁ f₂ hp₁ hp₂ τ hΦ (T₁ g).val
  have secondRepresentative :=
    congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker) subgroupCoordinate.symm
  dsimp (config := { instances := true }) only [firstBase, secondBase]
    at firstRepresentative secondRepresentative
  have firstCoordinate := firstRepresentative.trans secondRepresentative
  have coverCoordinate := arithmeticPreimageCoverAbelianEquivOfFirst_mk_of_first_eq
    π₁ π₂
    (schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u hu k κ f₁ f₂ hp₁ hp₂ τ hΦ)
    (schemeIsoFieldSourceFirstEquiv_over_base Φ a ha p₁ p₂ u hu k κ f₁ f₂ hp₁ hp₂ τ hΦ)
    G (T₁ g) (T₂ (stageSchemeEquiv g))
    firstCoordinate
  dsimp (config := { instances := true }) only [firstBase, secondBase]
    at coverCoordinate ⊢
  exact abelianSquare_mk_of_representative stageSchemeEquiv T₁ T₂
    (arithmeticPreimageCoverAbelianEquivOfFirst π₁ π₂
      (schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ u hu k κ f₁ f₂ hp₁ hp₂ τ hΦ)
      (schemeIsoFieldSourceFirstEquiv_over_base Φ a ha p₁ p₂ u hu k κ f₁ f₂ hp₁ hp₂ τ hΦ)
      G) g coverCoordinate

end SchemeStages

end AnabelianGeometry.FiniteField.ArithmeticSection
