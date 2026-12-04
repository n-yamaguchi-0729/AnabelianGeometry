/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayBaseChange
public import Nyll.AnabelianGeometry.FiniteField.RayClass.ConstantStageRayReconstruction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageComparison
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenericMarkedSchemeAbelianComparison
public import Nyll.AnabelianGeometry.FunctionField.GenericSourceSchemeReconstruction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayReconstruction
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-!
# The actual reconstructed constant-stage schemes and their full abelian maps

At each good constant stage, the same reconstructed multiplicative map has
an additive realization from the geometric limit. Its original normalized
orders realize the recovered closed points on the actual proper and open
constant-cover models. The supplied-source full arithmetic abelian comparison
then identifies the entire native group map with the same marked stage map.
The specified native closure extension is retained throughout.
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
  GeometricallyIntegral.comp_of_isOpenImmersion

/-- The full abelian map induced by the specified field-compatible scheme isomorphism. -/
def genericSchemeIsoFieldSourceAbelianEquiv
    {F₁ F₂ : Type} [Field F₁] [Field F₂]
    {V₁ V₂ : Scheme} [IsIntegral V₁] [IsIntegral V₂]
    (Φ : F₁ ≃+* F₂)
    (a : SeparableClosure F₁ ≃+* SeparableClosure F₂)
    (ha : ∀ x, a (algebraMap F₁ (SeparableClosure F₁) x) =
      algebraMap F₂ (SeparableClosure F₂) (Φ x))
    (p₁ : Spec (.of F₁) ⟶ V₁) (p₂ : Spec (.of F₂) ⟶ V₂)
    (u : V₁ ≅ V₂)
    (hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂) :
    TopologicalAbelianization π₁ᵉᵗ(ξ F₁(SeparableClosure F₁) ≫ p₁) ≃ₜ*
      TopologicalAbelianization π₁ᵉᵗ(ξ F₂(SeparableClosure F₂) ≫ p₂) :=
  TopologicalAbelianization.congr
    (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ u hsource)

/-- The same reconstruction and scheme comparison proposition over abstract stage fields. -/
public def genericSchemeAbelianReconstructionStatement
    {k constants F₁ F₂ : Type} [Field k] [Finite k] [Field constants] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra constants F₁]
    [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
    [FunctionField k F₁] [HasPrincipalDivisors k F₁]
    [Algebra k F₂] [Algebra constants F₂]
    [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
    [FunctionField k F₂] [HasPrincipalDivisors k F₂]
    {V₁ V₂ compactSource compactTarget : Scheme} [IsIntegral V₁] [IsIntegral V₂]
    (c₁ : compactSource ⟶ Spec (.of constants)) (c₂ : compactTarget ⟶ Spec (.of constants))
    (j₁ : V₁ ⟶ compactSource) (j₂ : V₂ ⟶ compactTarget)
    (p₁ : Spec (.of F₁) ⟶ V₁) (p₂ : Spec (.of F₂) ⟶ V₂)
    (eClosed : closedPoints compactSource ≃ closedPoints compactTarget)
    (nativeAbelian :
      TopologicalAbelianization π₁ᵉᵗ(ξ F₁(SeparableClosure F₁) ≫ p₁) ≃ₜ*
        TopologicalAbelianization π₁ᵉᵗ(ξ F₂(SeparableClosure F₂) ≫ p₂))
    (m₁ : FunctionField.RayClass.Modulus k F₁)
    (m₂ : FunctionField.RayClass.Modulus k F₂)
    (places : Place k F₁ ≃ Place k F₂)
    (ray : (localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup m₁) ≃*
      (localAbsoluteAbelianProfinite F₂ ⧸ artinRaySubgroup m₂))
    (hclosure : ∀ w g,
      g ∈ (localRayAbsoluteArtin m₁ w).range.topologicalClosure ↔
        ray g ∈ (localRayAbsoluteArtin m₂ (places w)).range.topologicalClosure)
    (hdegree : ∀ g, rayAbelianDegree m₂ (ray g) = rayAbelianDegree m₁ g) : Prop :=
    ∀ (hb₁ : ∀ w : Place k F₁, ∃ z : Place k F₁, z ≠ w ∧ m₁ z ≠ 0)
    (hb₂ : ∀ w : Place k F₂, ∃ z : Place k F₂, z ≠ w ∧ m₂ z ≠ 0)
    (hz₁ : m₁ ≠ 0) (hz₂ : m₂ ≠ 0)
    (Φ : F₁ ≃+* F₂)
    (_ : Φ.toMulEquiv = reconstructedRayFunction
      (k₁ := k) (K₁ := F₁) (k₂ := k) (K₂ := F₂)
      m₁ m₂ places ray hclosure hdegree
      hb₁ hb₂ hz₁ hz₂)
    (a : SeparableClosure F₁ ≃+* SeparableClosure F₂)
    (ha : ∀ x, a (algebraMap F₁ (SeparableClosure F₁) x) =
      algebraMap F₂ (SeparableClosure F₂) (Φ x)),
    ∃ τ : constants ≃+* constants,
      (∀ x : constants, Φ (algebraMap constants F₁ x) = algebraMap constants F₂ (τ x)) ∧
      ∃ (eC : compactSource ≅ compactTarget) (u : V₁ ≅ V₂),
        (eC.hom ≫ c₂ ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) = c₁) ∧
        (∀ x : closedPoints compactSource, eC.hom x.val = (eClosed x).val) ∧
        (u.hom ≫ j₂ = j₁ ≫ eC.hom) ∧
        ∃ hsource : p₁ ≫ u.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂,
          nativeAbelian =
            genericSchemeIsoFieldSourceAbelianEquiv
              (F₁ := F₁) (F₂ := F₂) (V₁ := V₁) (V₂ := V₂)
              Φ a ha p₁ p₂ u hsource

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
  (hhyperbolic₁ : 0 < 2 * (geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "eN" => constantStageMarkedEquiv k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he
local notation "heN" => constantStageMarkedEquiv_over_base
  k κ Ω₁ Ω₂ (j₁ ≫ c₁) (j₂ ≫ c₂) n sigma e he
local notation "hhyperE₁" => (Iff.mpr (constantCover_hyperbolic_iff k E κ c₁ j₁)) hhyperbolic₁
local notation "hhyperE₂" => (Iff.mpr (constantCover_hyperbolic_iff k E κ c₂ j₂)) hhyperbolic₂

local notation "eX" => constantStageClosedBaseEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "v" => constantStageRayPlaceEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "γ" => constantStageRayEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
  sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "hclosure" => constantStageRayEquiv_localClosure
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "hdegree" => constantStageRayEquiv_degree
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

/-- The original native abelian endpoints, with their canonical coefficient owners fixed. -/
public def constantStageSchemeNativeAbelianEquivType : Type _ :=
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
    TopologicalAbelianization π₁ᵉᵗ(s₁) ≃ₜ* TopologicalAbelianization π₁ᵉᵗ(s₂)

/-- The same native marked abelian map, exported with the compact native endpoint type. -/
public def constantStageSchemeNativeAbelianEquiv :
    constantStageSchemeNativeAbelianEquivType
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n) :=
  (show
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
    TopologicalAbelianization π₁ᵉᵗ(s₁) ≃ₜ* TopologicalAbelianization π₁ᵉᵗ(s₂) from by
    intro noethX₁ noethX₂ noethU₁ noethU₂
    let nativeAbelianSupplier := constantStageRayNativeAbelianEquiv
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n) (sigma := sigma) (e := e) (he := he)
    intro baseAlgebra₁ baseAlgebra₂ closureAlgebra₁ closureAlgebra₂ baseTower₁ baseTower₂
    exact nativeAbelianSupplier)

/-- The original closedpoint equivalence type with canonical coefficient owners. -/
public def constantStageSchemeClosedPointEquivType : Type _ :=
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
    closedPoints Y₁ ≃ closedPoints Y₂

/-- The actual closedpoint equivalence, exported through its compact type. -/
public def constantStageSchemeClosedPointEquiv :
    constantStageSchemeClosedPointEquivType
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n) :=
  (show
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
    closedPoints Y₁ ≃ closedPoints Y₂ from by
    intro noethX₁ noethX₂ noethU₁ noethU₂
    let actualSupplier := eX
    intro baseAlgebra₁ baseAlgebra₂ closureAlgebra₁ closureAlgebra₂ baseTower₁ baseTower₂
    exact actualSupplier)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual constant-stage closedpoint correspondence preserves the open boundary. -/
theorem constantStageSchemeClosedPointEquiv_boundary :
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
    let stageClosedPoints : closedPoints Y₁ ≃ closedPoints Y₂ :=
      constantStageSchemeClosedPointEquiv
        (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
        (j₁ := j₁) (j₂ := j₂) (n := n)
        (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
        (firstOriginalFunctionField := firstOriginalFunctionField)
        (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
        (secondOriginalFunctionField := secondOriginalFunctionField)
        (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
        (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    ∀ x : closedPoints Y₁,
      x.val ∉ Set.range jE₁ ↔ (stageClosedPoints x).val ∉ Set.range jE₂ := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
  let stageMarked := eN
  let stageMarking := heN
  intro firstBaseAlgebra secondBaseAlgebra firstClosureBaseAlgebra secondClosureBaseAlgebra
    firstClosureBaseTower secondClosureBaseTower stageClosedPoints x
  let firstStageConstantAlgebra : Algebra E L₁ :=
    constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
  let secondStageConstantAlgebra : Algebra E L₂ :=
    constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
  let firstStageConstantTower : IsScalarTower k E L₁ :=
    constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
  let secondStageConstantTower : IsScalarTower k E L₂ :=
    constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
  let firstStageSourceDominant : IsDominant p₁ :=
    constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
  let secondStageSourceDominant : IsDominant p₂ :=
    constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
  let firstStageSourcePreimmersion : IsPreimmersion p₁ :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
  let secondStageSourcePreimmersion : IsPreimmersion p₂ :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
  let nativeStructure₁ : (W₁).left ⟶ Spec (.of E) :=
    Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁)
  let nativeStructure₂ : (W₂).left ⟶ Spec (.of E) :=
    Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂)
  have firstStructure : jE₁ ≫ cE₁ = nativeStructure₁ :=
    constantBaseChangeOpen_structure k E c₁ j₁
  have secondStructure : jE₂ ≫ cE₂ = nativeStructure₂ :=
    constantBaseChangeOpen_structure k E c₂ j₂
  exact genericMarkedClosedBaseEquivOfSigma_boundary_of_structure_eq
    E κ cE₁ cE₂ jE₁ jE₂ p₁ p₂ sigma p hpSigma q hpq
    nativeStructure₁ nativeStructure₂ firstStructure secondStructure
    stageMarked stageMarking hhyperE₁ hhyperE₂ x

/-- The original place equivalence type with canonical coefficient owners. -/
public def constantStageSchemePlaceEquivType : Type _ :=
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
    Place k L₁ ≃ Place k L₂

/-- The actual place equivalence, exported through its compact type. -/
public def constantStageSchemePlaceEquiv :
    constantStageSchemePlaceEquivType
      (k := k) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n) :=
  (show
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
    Place k L₁ ≃ Place k L₂ from by
    intro noethX₁ noethX₂ noethU₁ noethU₂
    let actualSupplier := v
    intro baseAlgebra₁ baseAlgebra₂ closureAlgebra₁ closureAlgebra₂ baseTower₁ baseTower₂
    exact actualSupplier)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Preservation of stage place orders gives preservation of orders at the actual closed points. -/
theorem constantStageSchemeClosedPointEquiv_order :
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
    let stageClosedPoints : closedPoints Y₁ ≃ closedPoints Y₂ :=
      constantStageSchemeClosedPointEquiv
        (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
        (j₁ := j₁) (j₂ := j₂) (n := n)
        (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
        (firstOriginalFunctionField := firstOriginalFunctionField)
        (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
        (secondOriginalFunctionField := secondOriginalFunctionField)
        (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
        (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    let stagePlaces : Place k L₁ ≃ Place k L₂ :=
      constantStageSchemePlaceEquiv
        (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
        (j₁ := j₁) (j₂ := j₂) (n := n)
        (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
        (firstOriginalFunctionField := firstOriginalFunctionField)
        (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
        (secondOriginalFunctionField := secondOriginalFunctionField)
        (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
        (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    ∀ (Φ : L₁ → L₂)
      (_ : ∀ (w : Place k L₁) (b : L₁), (stagePlaces w).ord (Φ b) = w.ord b)
      (x : closedPoints Y₁) (b : L₁),
      (vE₂ (stageClosedPoints x)).ord (Φ b) = (vE₁ x).ord b := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
    firstBaseAlgebra secondBaseAlgebra firstClosureBaseAlgebra secondClosureBaseAlgebra
    firstClosureBaseTower secondClosureBaseTower
    firstStageConstantAlgebra secondStageConstantAlgebra
    firstStageConstantTower secondStageConstantTower
    firstStageSourceDominant secondStageSourceDominant
    firstStageSourcePreimmersion secondStageSourcePreimmersion stageClosedPoints stagePlaces
    Φ horders x b
  have hplace : stagePlaces ((vE₁ x).forgetConstants (K := k)) =
      (vE₂ (stageClosedPoints x)).forgetConstants (K := k) := by
    have suppliedPlace := constantStageRayPlaceEquiv_apply
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
    simpa (config := { zetaDelta := true, instances := true }) only
      [constantStageSchemePlaceEquiv, constantStageSchemeClosedPointEquiv] using suppliedPlace
  have targetOrder := congrArg (fun w : Place k L₂ => w.ord (Φ b)) hplace
  exact targetOrder.symm.trans (horders ((vE₁ x).forgetConstants (K := k)) b)

/-- The original stage ray equivalence type with all sixteen class binders retained. -/
public def constantStageSchemeRayEquivType : Type _ :=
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
    ∀ [Algebra (RatFunc k) L₁]
      [IsScalarTower k (RatFunc k) L₁]
      [FunctionField k L₁]
      [Algebra (RatFunc E) L₁]
      [IsScalarTower E (RatFunc E) L₁]
      [FunctionField E L₁]
      [HasPrincipalDivisors k L₁]
      [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc k) L₂]
      [IsScalarTower k (RatFunc k) L₂]
      [FunctionField k L₂]
      [Algebra (RatFunc E) L₂]
      [IsScalarTower E (RatFunc E) L₂]
      [FunctionField E L₂]
      [HasPrincipalDivisors k L₂]
      [HasPrincipalDivisors E L₂],
    (localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁) ≃*
      (localAbsoluteAbelianProfinite L₂ ⧸ artinRaySubgroup stageModulus₂)

/-- The same stage ray map, applying its original API with the actual instance owners. -/
public def constantStageSchemeRayEquiv :
    constantStageSchemeRayEquivType
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n) :=
  (show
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
    ∀ [firstStageRatFuncAlgebra : Algebra (RatFunc k) L₁]
      [firstStageRatFuncTower : IsScalarTower k (RatFunc k) L₁]
      [firstStageFunctionField : FunctionField k L₁]
      [firstConstantRatFuncAlgebra : Algebra (RatFunc E) L₁]
      [firstConstantRatFuncTower : IsScalarTower E (RatFunc E) L₁]
      [firstConstantFunctionField : FunctionField E L₁]
      [firstStagePrincipalDivisors : HasPrincipalDivisors k L₁]
      [firstConstantPrincipalDivisors : HasPrincipalDivisors E L₁]
      [secondStageRatFuncAlgebra : Algebra (RatFunc k) L₂]
      [secondStageRatFuncTower : IsScalarTower k (RatFunc k) L₂]
      [secondStageFunctionField : FunctionField k L₂]
      [secondConstantRatFuncAlgebra : Algebra (RatFunc E) L₂]
      [secondConstantRatFuncTower : IsScalarTower E (RatFunc E) L₂]
      [secondConstantFunctionField : FunctionField E L₂]
      [secondStagePrincipalDivisors : HasPrincipalDivisors k L₂]
      [secondConstantPrincipalDivisors : HasPrincipalDivisors E L₂],
    (localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁) ≃*
      (localAbsoluteAbelianProfinite L₂ ⧸ artinRaySubgroup stageModulus₂) from by
    intro noethX₁ noethX₂ noethU₁ noethU₂
      baseAlgebra₁ baseAlgebra₂ closureAlgebra₁ closureAlgebra₂ baseTower₁ baseTower₂
      baseStageTower₁ baseStageTower₂ stageFiniteDimensional₁ stageFiniteDimensional₂
      sourceModulus₁ sourceModulus₂ stageModulus₁ stageModulus₂
      stageConstantAlgebra₁ stageConstantAlgebra₂ stageConstantTower₁ stageConstantTower₂
      sourceDominant₁ sourceDominant₂ sourcePreimmersion₁ sourcePreimmersion₂
      firstStageRatFuncAlgebra firstStageRatFuncTower firstStageFunctionField
      firstConstantRatFuncAlgebra firstConstantRatFuncTower firstConstantFunctionField
      firstStagePrincipalDivisors firstConstantPrincipalDivisors secondStageRatFuncAlgebra
      secondStageRatFuncTower secondStageFunctionField secondConstantRatFuncAlgebra
      secondConstantRatFuncTower secondConstantFunctionField secondStagePrincipalDivisors
      secondConstantPrincipalDivisors
    exact
      constantStageRayEquiv k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
        sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂)

/-- The exact degree property of the original stage ray map. -/
public def constantStageSchemeRayDegreeStatement : Prop :=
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
    ∀ [Algebra (RatFunc k) L₁]
      [IsScalarTower k (RatFunc k) L₁]
      [FunctionField k L₁]
      [Algebra (RatFunc E) L₁]
      [IsScalarTower E (RatFunc E) L₁]
      [FunctionField E L₁]
      [HasPrincipalDivisors k L₁]
      [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc k) L₂]
      [IsScalarTower k (RatFunc k) L₂]
      [FunctionField k L₂]
      [Algebra (RatFunc E) L₂]
      [IsScalarTower E (RatFunc E) L₂]
      [FunctionField E L₂]
      [HasPrincipalDivisors k L₂]
      [HasPrincipalDivisors E L₂],
    let actualStageRay := constantStageSchemeRayEquiv
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    ∀ (g : localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁),
    rayAbelianDegree stageModulus₂ (actualStageRay g) = rayAbelianDegree stageModulus₁ g

/-- The original degree theorem, applied with the same explicit class owners. -/
theorem constantStageSchemeRayDegree :
    constantStageSchemeRayDegreeStatement
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂) := by
  exact (show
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
    ∀ [firstStageRatFuncAlgebra : Algebra (RatFunc k) L₁]
      [firstStageRatFuncTower : IsScalarTower k (RatFunc k) L₁]
      [firstStageFunctionField : FunctionField k L₁]
      [firstConstantRatFuncAlgebra : Algebra (RatFunc E) L₁]
      [firstConstantRatFuncTower : IsScalarTower E (RatFunc E) L₁]
      [firstConstantFunctionField : FunctionField E L₁]
      [firstStagePrincipalDivisors : HasPrincipalDivisors k L₁]
      [firstConstantPrincipalDivisors : HasPrincipalDivisors E L₁]
      [secondStageRatFuncAlgebra : Algebra (RatFunc k) L₂]
      [secondStageRatFuncTower : IsScalarTower k (RatFunc k) L₂]
      [secondStageFunctionField : FunctionField k L₂]
      [secondConstantRatFuncAlgebra : Algebra (RatFunc E) L₂]
      [secondConstantRatFuncTower : IsScalarTower E (RatFunc E) L₂]
      [secondConstantFunctionField : FunctionField E L₂]
      [secondStagePrincipalDivisors : HasPrincipalDivisors k L₂]
      [secondConstantPrincipalDivisors : HasPrincipalDivisors E L₂],
    let actualStageRay := constantStageSchemeRayEquiv
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    ∀ (g : localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁),
    rayAbelianDegree stageModulus₂ (actualStageRay g) = rayAbelianDegree stageModulus₁ g from by
    intro noethX₁ noethX₂ noethU₁ noethU₂
      baseAlgebra₁ baseAlgebra₂ closureAlgebra₁ closureAlgebra₂ baseTower₁ baseTower₂
      baseStageTower₁ baseStageTower₂ stageFiniteDimensional₁ stageFiniteDimensional₂
      sourceModulus₁ sourceModulus₂ stageModulus₁ stageModulus₂
      stageConstantAlgebra₁ stageConstantAlgebra₂ stageConstantTower₁ stageConstantTower₂
      sourceDominant₁ sourceDominant₂ sourcePreimmersion₁ sourcePreimmersion₂
      firstStageRatFuncAlgebra firstStageRatFuncTower firstStageFunctionField
      firstConstantRatFuncAlgebra firstConstantRatFuncTower firstConstantFunctionField
      firstStagePrincipalDivisors firstConstantPrincipalDivisors secondStageRatFuncAlgebra
      secondStageRatFuncTower secondStageFunctionField secondConstantRatFuncAlgebra
      secondConstantRatFuncTower secondConstantFunctionField secondStagePrincipalDivisors
      secondConstantPrincipalDivisors actualStageRay g
    exact
      constantStageRayEquiv_degree k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ n
        sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ g)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Realizing the constant-stage closedpoint map gives the supplied native abelian map. -/
theorem constantStageSchemeNativeAbelianEquiv_eq_schemeIso_of_closedPoints :
    let _ : IsLocallyNoetherian X₁ :=
      LocallyOfFiniteType.isLocallyNoetherian c₁
    let _ : IsLocallyNoetherian X₂ :=
      LocallyOfFiniteType.isLocallyNoetherian c₂
    let _ : IsLocallyNoetherian U₁ :=
      isLocallyNoetherian_of_isOpenImmersion j₁
    let _ : IsLocallyNoetherian U₂ :=
      isLocallyNoetherian_of_isOpenImmersion j₂
    let nativeAbelian := constantStageSchemeNativeAbelianEquiv
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n) (sigma := sigma) (e := e) (he := he)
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
    let actualSource₁ : Spec (.of L₁) ⟶ (W₁).left := p₁
    let actualSource₂ : Spec (.of L₂) ⟶ (W₂).left := p₂
    let _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    let stageClosedPoints : closedPoints Y₁ ≃ closedPoints Y₂ :=
      constantStageSchemeClosedPointEquiv
        (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
        (j₁ := j₁) (j₂ := j₂) (n := n)
        (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
        (firstOriginalFunctionField := firstOriginalFunctionField)
        (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
        (secondOriginalFunctionField := secondOriginalFunctionField)
        (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
        (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    ∀ (Φ : L₁ ≃+* L₂) (τ : E ≃+* E)
      (_ : ∀ x : E, Φ (algebraMap E L₁ x) = algebraMap E L₂ (τ x))
      (eC : Y₁ ≅ Y₂) (u : (W₁).left ≅ (W₂).left)
      (_ : u.hom ≫ jE₂ = jE₁ ≫ eC.hom)
      (_ : ∀ x : closedPoints Y₁, eC.hom x.val = (stageClosedPoints x).val)
      (hsource : actualSource₁ ≫ u.hom =
        Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ actualSource₂)
      (a : SeparableClosure L₁ ≃+* SeparableClosure L₂)
      (ha : ∀ x, a (algebraMap L₁ (SeparableClosure L₁) x) =
        algebraMap L₂ (SeparableClosure L₂) (Φ x)),
      nativeAbelian = genericSchemeIsoFieldSourceAbelianEquiv Φ a ha
        actualSource₁ actualSource₂ u hsource := by
  intro firstCompactNoetherian secondCompactNoetherian firstOpenNoetherian secondOpenNoetherian
  let stageMarked := eN
  let stageMarking := heN
  intro nativeAbelian firstBaseAlgebra secondBaseAlgebra firstClosureBaseAlgebra
    secondClosureBaseAlgebra firstClosureBaseTower secondClosureBaseTower actualSource₁
    actualSource₂ firstStageConstantAlgebra secondStageConstantAlgebra stageClosedPoints
    Φ τ hτ eC u hu hclosed hsource a ha
  let firstStageConstantTower : IsScalarTower k E L₁ :=
    constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
  let secondStageConstantTower : IsScalarTower k E L₂ :=
    constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
  let firstStageSourceDominant : IsDominant actualSource₁ :=
    constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
  let secondStageSourceDominant : IsDominant actualSource₂ :=
    constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
  let firstStageSourcePreimmersion : IsPreimmersion actualSource₁ :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
  let secondStageSourcePreimmersion : IsPreimmersion actualSource₂ :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
  let nativeStructure₁ : (W₁).left ⟶ Spec (.of E) :=
    Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₁ ≫ c₁)
  let nativeStructure₂ : (W₂).left ⟶ Spec (.of E) :=
    Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k E))) (j₂ ≫ c₂)
  have firstStructure : jE₁ ≫ cE₁ = nativeStructure₁ :=
    constantBaseChangeOpen_structure k E c₁ j₁
  have secondStructure : jE₂ ≫ cE₂ = nativeStructure₂ :=
    constantBaseChangeOpen_structure k E c₂ j₂
  have comparison :=
    genericMarkedArithmeticAbelianEquiv_eq_schemeIso_of_closedBase_of_structure_eq
      E κ cE₁ cE₂ jE₁ jE₂ actualSource₁ hp₁ actualSource₂ hp₂ sigma p hpSigma q hpq
      hhyperE₁ hhyperE₂ Φ τ hτ u eC hu hsource a ha
      nativeStructure₁ nativeStructure₂ firstStructure secondStructure
      stageMarked stageMarking hclosed
  exact comparison

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The exact constant-stage scheme and abelian comparison proposition. -/
public def constantStageSchemeIsoWithAbelianStatement : Prop :=
    let +zeta _ : IsLocallyNoetherian X₁ :=
      LocallyOfFiniteType.isLocallyNoetherian c₁
    let +zeta _ : IsLocallyNoetherian X₂ :=
      LocallyOfFiniteType.isLocallyNoetherian c₂
    let +zeta _ : IsLocallyNoetherian U₁ :=
      isLocallyNoetherian_of_isOpenImmersion j₁
    let +zeta _ : IsLocallyNoetherian U₂ :=
      isLocallyNoetherian_of_isOpenImmersion j₂
    let +zeta nativeAbelian := constantStageSchemeNativeAbelianEquiv
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n) (sigma := sigma) (e := e) (he := he)
    let +zeta _ : Algebra k U₁.functionField :=
      (j₁ ≫ c₁).functionFieldAlgebra
    let +zeta _ : Algebra k U₂.functionField :=
      (j₂ ≫ c₂).functionFieldAlgebra
    let +zeta _ : Algebra k Ω₁ :=
      ((algebraMap U₁.functionField Ω₁).comp (algebraMap k U₁.functionField)).toAlgebra
    let +zeta _ : Algebra k Ω₂ :=
      ((algebraMap U₂.functionField Ω₂).comp (algebraMap k U₂.functionField)).toAlgebra
    let +zeta _ : IsScalarTower k U₁.functionField Ω₁ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let +zeta _ : IsScalarTower k U₂.functionField Ω₂ :=
      IsScalarTower.of_algebraMap_eq' rfl
    let +zeta actualSource₁ : Spec (.of L₁) ⟶ (W₁).left := p₁
    let +zeta actualSource₂ : Spec (.of L₂) ⟶ (W₂).left := p₂
    let +zeta _baseStageTower₁ : IsScalarTower k U₁.functionField L₁ :=
      IntermediateField.isScalarTower L₁
    let +zeta _baseStageTower₂ : IsScalarTower k U₂.functionField L₂ :=
      IntermediateField.isScalarTower L₂
    let +zeta _stageFiniteDimensional₁ : FiniteDimensional U₁.functionField L₁ :=
      (fullConstantDegreeStage k U₁.functionField Ω₁ n).finiteDimensional
    let +zeta _stageFiniteDimensional₂ : FiniteDimensional U₂.functionField L₂ :=
      (fullConstantDegreeStage k U₂.functionField Ω₂ n).finiteDimensional
    let +zeta sourceModulus₁ : FunctionField.RayClass.Modulus k U₁.functionField :=
      openSourceBoundaryModulus c₁ j₁
    let +zeta sourceModulus₂ : FunctionField.RayClass.Modulus k U₂.functionField :=
      openSourceBoundaryModulus c₂ j₂
    let +zeta stageModulus₁ : FunctionField.RayClass.Modulus k L₁ :=
      reindexAlongPlaces L₁ sourceModulus₁
    let +zeta stageModulus₂ : FunctionField.RayClass.Modulus k L₂ :=
      reindexAlongPlaces L₂ sourceModulus₂
    let +zeta _ : Algebra E L₁ :=
      constantDegreeStageConstantAlgebra k κ Ω₁ (j₁ ≫ c₁) n
    let +zeta _ : Algebra E L₂ :=
      constantDegreeStageConstantAlgebra k κ Ω₂ (j₂ ≫ c₂) n
    ∀ [Algebra (RatFunc k) L₁] [IsScalarTower k (RatFunc k) L₁] [FunctionField k L₁]
      [Algebra (RatFunc E) L₁] [IsScalarTower E (RatFunc E) L₁] [FunctionField E L₁]
      [HasPrincipalDivisors k L₁] [HasPrincipalDivisors E L₁]
      [Algebra (RatFunc k) L₂] [IsScalarTower k (RatFunc k) L₂] [FunctionField k L₂]
      [Algebra (RatFunc E) L₂] [IsScalarTower E (RatFunc E) L₂] [FunctionField E L₂]
      [HasPrincipalDivisors k L₂] [HasPrincipalDivisors E L₂],
    let +zeta stageClosedPoints : closedPoints Y₁ ≃ closedPoints Y₂ :=
      constantStageSchemeClosedPointEquiv
        (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
        (j₁ := j₁) (j₂ := j₂) (n := n)
        (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
        (firstOriginalFunctionField := firstOriginalFunctionField)
        (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
        (secondOriginalFunctionField := secondOriginalFunctionField)
        (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
        (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    let +zeta stagePlaces : Place k L₁ ≃ Place k L₂ :=
      constantStageSchemePlaceEquiv
        (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
        (j₁ := j₁) (j₂ := j₂) (n := n)
        (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
        (firstOriginalFunctionField := firstOriginalFunctionField)
        (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
        (secondOriginalFunctionField := secondOriginalFunctionField)
        (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
        (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    let +zeta stageRay :
        (localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁) ≃*
          (localAbsoluteAbelianProfinite L₂ ⧸ artinRaySubgroup stageModulus₂) :=
      constantStageSchemeRayEquiv
        (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
        (j₁ := j₁) (j₂ := j₂) (n := n)
        (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
        (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
        (firstOriginalFunctionField := firstOriginalFunctionField)
        (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
        (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
        (secondOriginalFunctionField := secondOriginalFunctionField)
        (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
        (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    let +zeta stageClosure : ∀ (w : Place k L₁)
        (g : localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁),
        g ∈ (localRayAbsoluteArtin stageModulus₁ w).range.topologicalClosure ↔
          stageRay g ∈
            (localRayAbsoluteArtin stageModulus₂ (stagePlaces w)).range.topologicalClosure := by
      have suppliedClosure := hclosure
      dsimp (config := { zetaDelta := true, instances := true }) only
        [stagePlaces, stageRay, constantStageSchemePlaceEquiv,
          constantStageSchemeRayEquiv,
          ConstantStageRayData.LocalClosureOfFields] at suppliedClosure ⊢
      with_reducible exact suppliedClosure
    let +zeta stageDegree := constantStageSchemeRayDegree
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
    genericSchemeAbelianReconstructionStatement
      (k := k) (constants := E) (F₁ := L₁) (F₂ := L₂)
      (V₁ := (W₁).left) (V₂ := (W₂).left) (compactSource := Y₁) (compactTarget := Y₂)
      cE₁ cE₂ jE₁ jE₂ actualSource₁ actualSource₂ stageClosedPoints nativeAbelian
      stageModulus₁ stageModulus₂ stagePlaces stageRay
      stageClosure stageDegree

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Every additive realization of the same good-stage reconstructed map
has actual constant-cover scheme models whose full native arithmetic
abelian map is the one extracted from the original marked stage input. -/
theorem exists_constantStageSchemeIso_with_abelian :
    constantStageSchemeIsoWithAbelianStatement
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂)
      (c₁ := c₁) (c₂ := c₂) (j₁ := j₁) (j₂ := j₂) (n := n)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂) := by
  delta constantStageSchemeIsoWithAbelianStatement
  let _ : IsLocallyNoetherian X₁ :=
    LocallyOfFiniteType.isLocallyNoetherian c₁
  let _ : IsLocallyNoetherian X₂ :=
    LocallyOfFiniteType.isLocallyNoetherian c₂
  let _ : IsLocallyNoetherian U₁ :=
    isLocallyNoetherian_of_isOpenImmersion j₁
  let _ : IsLocallyNoetherian U₂ :=
    isLocallyNoetherian_of_isOpenImmersion j₂
  let nativeAbelian := constantStageSchemeNativeAbelianEquiv
    (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
    (j₁ := j₁) (j₂ := j₂) (n := n) (sigma := sigma) (e := e) (he := he)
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
  let actualSource₁ : Spec (.of L₁) ⟶ (W₁).left := p₁
  let actualSource₂ : Spec (.of L₂) ⟶ (W₂).left := p₂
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
  intro firstStageRatFuncAlgebra firstStageRatFuncTower firstStageFunctionField
    firstConstantRatFuncAlgebra firstConstantRatFuncTower firstConstantFunctionField
    firstStagePrincipalDivisors firstConstantPrincipalDivisors secondStageRatFuncAlgebra
    secondStageRatFuncTower secondStageFunctionField secondConstantRatFuncAlgebra
    secondConstantRatFuncTower secondConstantFunctionField secondStagePrincipalDivisors
    secondConstantPrincipalDivisors
  let stageClosedPoints : closedPoints Y₁ ≃ closedPoints Y₂ :=
    constantStageSchemeClosedPointEquiv
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
  let stagePlaces : Place k L₁ ≃ Place k L₂ :=
    constantStageSchemePlaceEquiv
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
  let stageRay :
      (localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁) ≃*
        (localAbsoluteAbelianProfinite L₂ ⧸ artinRaySubgroup stageModulus₂) :=
    constantStageSchemeRayEquiv
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
  let stageClosure : ∀ (w : Place k L₁)
      (g : localAbsoluteAbelianProfinite L₁ ⧸ artinRaySubgroup stageModulus₁),
      g ∈ (localRayAbsoluteArtin stageModulus₁ w).range.topologicalClosure ↔
        stageRay g ∈
          (localRayAbsoluteArtin stageModulus₂ (stagePlaces w)).range.topologicalClosure := by
    have suppliedClosure := hclosure
    dsimp (config := { zetaDelta := true, instances := true }) only
      [stagePlaces, stageRay, constantStageSchemePlaceEquiv,
        constantStageSchemeRayEquiv,
        ConstantStageRayData.LocalClosureOfFields] at suppliedClosure ⊢
    with_reducible exact suppliedClosure
  let stageDegree := constantStageSchemeRayDegree
    (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
    (j₁ := j₁) (j₂ := j₂) (n := n)
    (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
    (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
    (firstOriginalFunctionField := firstOriginalFunctionField)
    (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
    (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
    (secondOriginalFunctionField := secondOriginalFunctionField)
    (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
    (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
  change genericSchemeAbelianReconstructionStatement
    (k := k) (constants := E) (F₁ := L₁) (F₂ := L₂)
    (V₁ := (W₁).left) (V₂ := (W₂).left) (compactSource := Y₁) (compactTarget := Y₂)
    cE₁ cE₂ jE₁ jE₂ actualSource₁ actualSource₂ stageClosedPoints nativeAbelian
    stageModulus₁ stageModulus₂ stagePlaces stageRay stageClosure stageDegree
  unfold genericSchemeAbelianReconstructionStatement
  intro hb₁ hb₂ hz₁ hz₂ Φ hΦ a ha
  let firstStageConstantTower : IsScalarTower k E L₁ :=
    constantDegreeStageConstant_isScalarTower k κ Ω₁ (j₁ ≫ c₁) n
  let secondStageConstantTower : IsScalarTower k E L₂ :=
    constantDegreeStageConstant_isScalarTower k κ Ω₂ (j₂ ≫ c₂) n
  let firstStageSourceDominant : IsDominant actualSource₁ :=
    constantDegreeStageGenericSource_isDominant k κ Ω₁ (j₁ ≫ c₁) n
  let secondStageSourceDominant : IsDominant actualSource₂ :=
    constantDegreeStageGenericSource_isDominant k κ Ω₂ (j₂ ≫ c₂) n
  let firstStageSourcePreimmersion : IsPreimmersion actualSource₁ :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω₁ (j₁ ≫ c₁) n
  let secondStageSourcePreimmersion : IsPreimmersion actualSource₂ :=
    constantDegreeStageGenericSource_isPreimmersion k κ Ω₂ (j₂ ≫ c₂) n
  have rayOrders (w : Place k L₁) (b : L₁) :
      (stagePlaces w).ord (Φ b) = w.ord b := by
    have h := reconstructedRayFunction_order
      stageModulus₁ stageModulus₂ stagePlaces stageRay stageClosure stageDegree
      hb₁ hb₂ hz₁ hz₂ b w
    have hvalue : Φ b = reconstructedRayFunction
        stageModulus₁ stageModulus₂ stagePlaces stageRay stageClosure stageDegree
        hb₁ hb₂ hz₁ hz₂ b := congrArg (fun f : L₁ ≃* L₂ => f b) hΦ
    rw [← hvalue] at h
    exact h
  have hord (x : closedPoints Y₁) (b : L₁) :
      (vE₂ (stageClosedPoints x)).ord (Φ b) = (vE₁ x).ord b := by
    exact constantStageSchemeClosedPointEquiv_order
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
      Φ rayOrders x b
  have hboundary (x : closedPoints Y₁) :
      x.val ∉ Set.range jE₁ ↔ (stageClosedPoints x).val ∉ Set.range jE₂ := by
    exact constantStageSchemeClosedPointEquiv_boundary
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂) x
  obtain ⟨τ, hτ, eC, u, heC, hclosed, hu, hsource⟩ :=
    AnabelianGeometry.FunctionField.exists_genericSourceSchemeIso_of_place_order
      cE₁ jE₁ p₁ hp₁ cE₂ jE₂ p₂ hp₂ Φ stageClosedPoints hord hboundary
  refine ⟨τ, hτ, eC, u, heC, hclosed, hu, hsource, ?_⟩
  have comparisonArgs0 :=
    constantStageSchemeNativeAbelianEquiv_eq_schemeIso_of_closedPoints
      (k := k) (κ := κ) (Ω₁ := Ω₁) (Ω₂ := Ω₂) (c₁ := c₁) (c₂ := c₂)
      (j₁ := j₁) (j₂ := j₂) (n := n)
      (firstOriginalRatFuncAlgebra := firstOriginalRatFuncAlgebra)
      (firstOriginalRatFuncTower := firstOriginalRatFuncTower)
      (firstOriginalFunctionField := firstOriginalFunctionField)
      (secondOriginalRatFuncAlgebra := secondOriginalRatFuncAlgebra)
      (secondOriginalRatFuncTower := secondOriginalRatFuncTower)
      (secondOriginalFunctionField := secondOriginalFunctionField)
      (sigma := sigma) (p := p) (hpSigma := hpSigma) (q := q) (hpq := hpq)
      (e := e) (he := he) (hhyperbolic₁ := hhyperbolic₁) (hhyperbolic₂ := hhyperbolic₂)
  have comparisonArgs1 := comparisonArgs0 Φ
  have comparisonArgs2 := comparisonArgs1 τ
  have comparisonArgs3 := comparisonArgs2 hτ
  have comparisonArgs4 := comparisonArgs3 eC
  have comparisonArgs5 := comparisonArgs4 u
  have comparisonArgs6 := comparisonArgs5 hu
  have comparisonArgs7 := comparisonArgs6 hclosed
  have comparisonArgs8 := comparisonArgs7 hsource
  have comparisonArgs9 := comparisonArgs8 a
  have comparisonArgs10 := comparisonArgs9 ha
  have suppliedComparison := comparisonArgs10
  dsimp (config := { zetaDelta := true, instances := true }) only
    [constantStageSchemeNativeAbelianEquivType] at suppliedComparison ⊢
  with_reducible_and_instances exact suppliedComparison
end AnabelianGeometry.FiniteField.ArithmeticSection
