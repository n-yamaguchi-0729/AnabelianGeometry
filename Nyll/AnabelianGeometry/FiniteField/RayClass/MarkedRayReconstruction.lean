/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedDegreeCoordinates

public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedBasePointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.FirstRayReconstruction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GenericFirstRayReconstruction
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverSourceRayGroups
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceArithmeticDegree
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.FirstQuotientKernelRelabel
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Basic.FunLike.Basic
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation

/-!
# Original ray and multiplicative reconstruction from the same marked map

The given mixed isomorphism supplies its own first map, its own original
closed-point correspondence, and both full local subgroup images. The
native degree marking has the same proved geometric kernel as the common
constant-closure marking. Relabeling those equal kernels preserves every
original representative and the full arithmetic abelianization map.

The actual source-place normalization primes are constructed at one
original point and its reconstructed target. Their first images agree
exactly, so the conjugators in ray reconstruction can be the identity.
The resulting ray map, its degree, its local closures, and the original
multiplicative field map all come from the same marked mixed input.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory TopologicalSpace
open EtaleFundamentalGroups.Inertia EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open LocalClassFieldTheory ClassFormation

namespace AnabelianGeometry.FiniteField

open ArithmeticSection

attribute [local instance]
  normalizationCommAlgGaloisAction
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

variable (k κ : Type u) [Field k] [Fintype k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsNormalIntegral C₁] [IsIntegral C₂] [IsNormalIntegral C₂]
  [IsAffine U₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "d₁" => genericFirstSourceArithmeticDegree k F₁ (j₁ ≫ c₁) p₁
local notation "d₂" => genericFirstSourceArithmeticDegree k F₂ (j₂ ≫ c₂) p₂
local notation "v₁" => openSourcePlaceEquiv c₁ j₁
local notation "v₂" => openSourcePlaceEquiv c₂ j₂
local notation "m₁" => openSourceBoundaryModulus c₁ j₁
local notation "m₂" => openSourceBoundaryModulus c₂ j₂
local notation "ι₁" => canonicalSourceDegreeFirstEquiv k κ (j₁ ≫ c₁)
local notation "ι₂" => canonicalSourceDegreeFirstEquiv k κ (j₂ ≫ c₂)
local notation "hker₁" =>
  (Eq.symm (canonicalSourceArithmeticDegree_ker_commonClosure k κ (j₁ ≫ c₁)))
local notation "hker₂" =>
  (Eq.symm (canonicalSourceArithmeticDegree_ker_commonClosure k κ (j₂ ≫ c₂)))

variable
  (e : ArithmeticQuotient sigma (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
      (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
      (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
      (U₂.genericExtensionMorphism (SeparableClosure U₂.functionField))) (e x) =
    arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
      (U₁.genericExtensionMorphism (SeparableClosure U₁.functionField))) x)

local notation "eκ" => firstEquivOfMarked sigma π₁ π₂ e he

local notation "eD" => markedDegreeFirstEquivOfSigma k κ c₁ c₂ j₁ j₂ sigma e he

variable
  (hhyperbolic₁ : 0 < 2 * (geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

local notation "eX" => closedBaseEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "pointMap" => firstCoverClosedPointEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "hboundary" => closedBaseEquivOfMarkedSigma_boundary
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- At a given closed first-cover point and its reconstructed target, the
actual normalization primes recover the same native inertia and decomposition images. -/
private theorem markedLocalGroupsAtCoverPoint :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (z : FirstCoverClosedPoint j₁ Ω₁ π₁),
    let targetPoint : FirstCoverClosedPoint j₂ Ω₂ π₂ := pointMap z
    let x := firstCoverClosedPointBase j₁ Ω₁ π₁ z
    let y := firstCoverClosedPointBase j₂ Ω₂ π₂ targetPoint
    ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
      (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ y).toValuationSubring Ω₂)),
      (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
        (arithmeticFirstMk (d₁).toMonoidHom.ker).toMonoidHom).map (eD).toMonoidHom) =
        (placeFieldSourceInertiaHom p₂ (v₂ y) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (d₂).toMonoidHom.ker).toMonoidHom ∧
      (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
        (arithmeticFirstMk (d₁).toMonoidHom.ker).toMonoidHom).map (eD).toMonoidHom) =
        (placeFieldSourceDecompositionHom p₂ (v₂ y) Q₂.asIdeal).range.map
          (arithmeticFirstMk (d₂).toMonoidHom.ker).toMonoidHom := by
  intro firstBaseAlgebra secondBaseAlgebra z targetPoint x y
  obtain ⟨Q₁, hQ₁, hD₁, hI₁⟩ :=
    firstCoverNormalizationPoint_exists_placeSourceGroups k κ c₁ j₁ z.val z.property
  have targetLift := firstCoverNormalizationPoint_exists_placeSourceGroups
    k κ c₂ j₂ targetPoint.val targetPoint.property
  obtain ⟨Q₂, hQ₂, hD₂, hI₂⟩ := targetLift
  have hI := firstCoverClosedPointMapOfMarkedSigma_inertia
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ z
  have hD :
      (MulAction.stabilizer (ArithmeticFirstQuotient (π₁).toMonoidHom.ker) z.val).map
        (eκ).toMonoidHom =
      MulAction.stabilizer (ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
        targetPoint.val :=
    firstCoverClosedPointMapOfMarkedSigma_decomposition
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ z
  rw [hI₁, hI₂] at hI
  have targetStep := hD.trans hD₂
  have sourceStep :=
    congrArg (fun H : Subgroup (ArithmeticFirstQuotient (π₁).toMonoidHom.ker) =>
      H.map (eκ).toMonoidHom) hD₁.symm
  have hDGroups := sourceStep.trans targetStep
  have normalπ₁ : (π₁).toMonoidHom.ker.Normal := MonoidHom.normal_ker (π₁).toMonoidHom
  have normalπ₂ : (π₂).toMonoidHom.ker.Normal := MonoidHom.normal_ker (π₂).toMonoidHom
  have normald₁ : (d₁).toMonoidHom.ker.Normal := MonoidHom.normal_ker (d₁).toMonoidHom
  have normald₂ : (d₂).toMonoidHom.ker.Normal := MonoidHom.normal_ker (d₂).toMonoidHom
  have relabelImage := @arithmeticFirstEquivRelabel_subgroup_image
    π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂)
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    (π₁).toMonoidHom.ker (d₁).toMonoidHom.ker normalπ₁ normald₁
    (π₂).toMonoidHom.ker (d₂).toMonoidHom.ker normalπ₂ normald₂
    hker₁ hker₂ eκ
  have hNativeI := relabelImage _ _ hI
  have hNativeD := relabelImage _ _ hDGroups
  exact ⟨⟨Q₁, hQ₁⟩, ⟨Q₂, hQ₂⟩, hNativeI, hNativeD⟩

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- One original lift and its uniquely reconstructed target provide
actual normalization primes at the actual corresponding places. Their
full inertia and decomposition images agree under the same native first
map, with no additional local reconstruction assumptions. -/
theorem markedDegreeFirstEquivOfSigma_localGroups :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (x : closedPoints C₁),
    ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
      (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂)),
      (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
        (arithmeticFirstMk (d₁).toMonoidHom.ker).toMonoidHom).map (eD).toMonoidHom) =
        (placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (d₂).toMonoidHom.ker).toMonoidHom ∧
      (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
        (arithmeticFirstMk (d₁).toMonoidHom.ker).toMonoidHom).map (eD).toMonoidHom) =
        (placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range.map
          (arithmeticFirstMk (d₂).toMonoidHom.ker).toMonoidHom := by
  intro firstBaseAlgebra secondBaseAlgebra x
  obtain ⟨z, rfl⟩ := firstCoverClosedPointBase_surjective j₁ Ω₁ π₁ x
  rw [closedBaseEquivOfMarkedSigma_base]
  exact markedLocalGroupsAtCoverPoint
    k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ z

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The recovered inertia images correspond with the identity as conjugator. -/
theorem markedInertiaConjugacy :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (x : closedPoints C₁),
    ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
      (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
      (b : ArithmeticFirstQuotient (d₂).toMonoidHom.ker),
      (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
        (arithmeticFirstMk (d₁).toMonoidHom.ker).toMonoidHom).map (eD).toMonoidHom) =
      ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
        (arithmeticFirstMk (d₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom := by
  intro firstBaseAlgebra secondBaseAlgebra x
  obtain ⟨Q₁, Q₂, hI, -⟩ := markedDegreeFirstEquivOfSigma_localGroups
    k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
  refine ⟨Q₁, Q₂, 1, ?_⟩
  have hconj : (MulAut.conj (1 : ArithmeticFirstQuotient (d₂).toMonoidHom.ker)).toMonoidHom =
      MonoidHom.id _ := by
    apply MonoidHom.ext
    intro g
    change 1 * g * 1⁻¹ = g
    rw [one_mul, inv_one, mul_one]
  rw [hconj, Subgroup.map_id]
  exact hI

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The recovered decomposition images correspond with the identity as conjugator. -/
theorem markedDecompositionConjugacy :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (x : closedPoints C₁),
    ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
      (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
      (b : ArithmeticFirstQuotient (d₂).toMonoidHom.ker),
      (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
        (arithmeticFirstMk (d₁).toMonoidHom.ker).toMonoidHom).map (eD).toMonoidHom) =
      ((placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range.map
        (arithmeticFirstMk (d₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom := by
  intro firstBaseAlgebra secondBaseAlgebra x
  obtain ⟨Q₁, Q₂, -, hD⟩ := markedDegreeFirstEquivOfSigma_localGroups
    k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
  refine ⟨Q₁, Q₂, 1, ?_⟩
  have hconj : (MulAut.conj (1 : ArithmeticFirstQuotient (d₂).toMonoidHom.ker)).toMonoidHom =
      MonoidHom.id _ := by
    apply MonoidHom.ext
    intro g
    change 1 * g * 1⁻¹ = g
    rw [one_mul, inv_one, mul_one]
  rw [hconj, Subgroup.map_id]
  exact hD

local notation "hI" => markedInertiaConjugacy
  k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "hD" => markedDecompositionConjugacy
  k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "hdegree" => markedDegreeFirstEquivOfSigma_over_base
  k κ c₁ c₂ j₁ j₂ sigma e he

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original function-field places supplied by the same reconstructed
closed-base correspondence. -/
def markedRayPlaceEquivOfSigma :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    Place k F₁ ≃ Place k F₂ := by
  intro firstBaseAlgebra secondBaseAlgebra
  exact originalFirstPlaceEquiv c₁ j₁ c₂ j₂ eX

local notation "eV" => markedRayPlaceEquivOfSigma
  k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original center is retained by the actual place correspondence. -/
theorem markedRayPlaceEquivOfSigma_apply :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (x : closedPoints C₁),
    eV (v₁ x) = v₂ (eX x) := by
  intro firstBaseAlgebra secondBaseAlgebra x
  exact originalFirstPlaceEquiv_apply c₁ j₁ c₂ j₂ eX x

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual native ray isomorphism induced by the original mixed map;
all local images used to construct it have already been recovered. -/
def markedRayEquivOfSigma :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁]
  [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
  [FunctionField k F₂] [HasPrincipalDivisors k F₂],
    (localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) ≃ₜ*
      (localAbsoluteAbelianProfinite F₂ ⧸ FunctionField.RayClass.artinRaySubgroup m₂) := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂
  exact originalFirstRayEquiv c₁ j₁ c₂ j₂ rfl eX eD hboundary hI

local notation "γ" => markedRayEquivOfSigma
  k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The ray isomorphism is induced by the full arithmetic abelianization
map of the same original marked mixed isomorphism. -/
theorem markedRayEquivOfSigma_abelian :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁]
  [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
  [FunctionField k F₂] [HasPrincipalDivisors k F₂]
      (a : TopologicalAbelianization π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁)),
    γ (originalBoundaryRayAbelianHom c₁ j₁ a) =
      originalBoundaryRayAbelianHom c₂ j₂
        (arithmeticAbelianEquivOfMarked sigma π₁ π₂ e he a) := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ a
  have h := originalFirstRayEquiv_abelian c₁ j₁ c₂ j₂ rfl eX eD hboundary hI a
  rw [markedDegreeFirstEquivOfSigma_abelian] at h
  exact h

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual ray map preserves normalized arithmetic degree. -/
theorem markedRayEquivOfSigma_degree :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁]
  [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
  [FunctionField k F₂] [HasPrincipalDivisors k F₂]
      (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁),
    FunctionField.RayClass.rayAbelianDegree m₂ (γ g) =
      FunctionField.RayClass.rayAbelianDegree m₁ g := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ g
  exact originalFirstRayEquiv_degree c₁ j₁ c₂ j₂ rfl eX eD hboundary hI hdegree g

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The exact original closed local Artin images are carried to each
other by the same ray map, in both directions. -/
theorem markedRayEquivOfSigma_localClosure :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁]
  [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
  [FunctionField k F₂] [HasPrincipalDivisors k F₂]
      (v : Place k F₁)
    (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁),
    g ∈ (FunctionField.RayClass.localRayAbsoluteArtin m₁ v).range.topologicalClosure ↔
      γ g ∈ (FunctionField.RayClass.localRayAbsoluteArtin m₂ (eV v)).range.topologicalClosure := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ v g
  exact originalFirstRayEquiv_localClosure c₁ j₁ c₂ j₂ rfl eX eD hboundary hI hD v g

variable (x₀ x₁ : closedPoints C₁) (hneq : x₀ ≠ x₁)
  (hx₀ : x₀.val ∉ Set.range j₁) (hx₁ : x₁.val ∉ Set.range j₁)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Multiplication on the original units reconstructed from this ray
map, with two actual distinct omitted points as reciprocity anchors. -/
def markedReconstructedFunctionUnitsOfSigma :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁]
  [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
  [FunctionField k F₂] [HasPrincipalDivisors k F₂],
    F₁ˣ ≃* F₂ˣ := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂
  exact originalFirstReconstructedFunctionUnits c₁ j₁ c₂ j₂ rfl eX eD hboundary hI hD hdegree
    x₀ x₁ hneq hx₀ hx₁

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same reconstructed multiplication on the actual original
function fields, including zero. -/
def markedReconstructedFunctionOfSigma :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁]
  [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
  [FunctionField k F₂] [HasPrincipalDivisors k F₂],
    F₁ ≃* F₂ := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂
  exact originalFirstReconstructedFunction c₁ j₁ c₂ j₂ rfl eX eD hboundary hI hD hdegree
    x₀ x₁ hneq hx₀ hx₁

local notation "φ" => markedReconstructedFunctionOfSigma
  k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
    x₀ x₁ hneq hx₀ hx₁

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Extending the reconstructed unit map to zero keeps every original
unit and its original multiplicative reconstruction. -/
theorem markedReconstructedFunctionOfSigma_apply_units :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁]
  [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
  [FunctionField k F₂] [HasPrincipalDivisors k F₂]
      (a : F₁ˣ),
    φ (a : F₁) =
      (markedReconstructedFunctionUnitsOfSigma
        k κ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
          x₀ x₁ hneq hx₀ hx₁ a : F₂) := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ a
  exact originalFirstReconstructedFunction_apply_units c₁ j₁ c₂ j₂ rfl eX eD hboundary hI hD hdegree
    x₀ x₁ hneq hx₀ hx₁ a

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same original multiplicative map preserves every normalized
integer order at the actual recovered place. -/
theorem markedReconstructedFunctionOfSigma_order :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁]
  [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
  [FunctionField k F₂] [HasPrincipalDivisors k F₂]
      (a : F₁) (v : Place k F₁),
    (eV v).ord (φ a) = v.ord a := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ a v
  exact originalFirstReconstructedFunction_order c₁ j₁ c₂ j₂ rfl eX eD hboundary hI hD hdegree
    x₀ x₁ hneq hx₀ hx₁ a v

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Full principal units at every actual omitted point are preserved
by this same original multiplication. -/
theorem markedReconstructedFunctionOfSigma_boundary :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁]
  [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
  [FunctionField k F₂] [HasPrincipalDivisors k F₂]
      (a : F₁) (x : closedPoints C₁)
    (_hx : x.val ∉ Set.range j₁),
    (v₂ (eX x)).HasValue (φ a) 1 ↔ (v₁ x).HasValue a 1 := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ a x hx
  exact originalFirstReconstructedFunction_boundary c₁ j₁ c₂ j₂ rfl eX eD hboundary hI hD hdegree
    x₀ x₁ hneq hx₀ hx₁ a x hx

end AnabelianGeometry.FiniteField
