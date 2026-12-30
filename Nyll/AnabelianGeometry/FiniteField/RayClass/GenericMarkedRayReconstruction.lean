/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenericMarkedDegreeCoordinates

public import Nyll.AnabelianGeometry.FiniteField.PointSections.MarkedBasePointReconstruction
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GenericFirstRayReconstruction
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenericSourceMarkedCoordinates
public import Nyll.EtaleFundamentalGroups.Inertia.SuppliedFirstCoverSourceRayGroups
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.FirstQuotientKernelRelabel
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceClosure

/-!
# Native ray reconstruction in the actual supplied generic fields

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

attribute [local instance] normalizationCommAlgGaloisAction
attribute [local instance] FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

private theorem subgroup_map_of_comparison
    {A B C D : Type*} [Group A] [Group B] [Group C] [Group D]
    (e : A ≃* B) (s : A ≃* C) (t : B ≃* D) (f : C ≃* D)
    (hsquare : ∀ x, t (e x) = f (s x))
    (H : Subgroup A) (J : Subgroup B)
    (hHJ : (H.map s.toMonoidHom).map f.toMonoidHom = J.map t.toMonoidHom) :
    H.map e.toMonoidHom = J := by
  apply Subgroup.ext
  intro y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : t (e x) ∈ J.map t.toMonoidHom := by
      rw [hsquare, ← hHJ]
      exact ⟨s x, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨z, hz, hze⟩ := hmem
    exact t.injective hze ▸ hz
  · intro hy
    have hmem : t y ∈ (H.map s.toMonoidHom).map f.toMonoidHom := by
      rw [hHJ]
      exact ⟨y, hy, rfl⟩
    obtain ⟨a, ⟨x, hx, rfl⟩, hxy⟩ := hmem
    exact ⟨x, hx, t.injective ((hsquare x).trans hxy)⟩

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
  {F₁ F₂ : Type u} [Field F₁] [Field F₂] [Algebra k F₁] [Algebra k F₂]
  (p₁ : Spec (.of F₁) ⟶ U₁) [IsDominant p₁] [IsPreimmersion p₁]
  (hp₁ : p₁ ≫ (j₁ ≫ c₁) = Spec.map (CommRingCat.ofHom (algebraMap k F₁)))
  (p₂ : Spec (.of F₂) ⟶ U₂) [IsDominant p₂] [IsPreimmersion p₂]
  (hp₂ : p₂ ≫ (j₂ ≫ c₂) = Spec.map (CommRingCat.ofHom (algebraMap k F₂)))
  (sigma : Set ℕ) (p : ℕ+) [Fact (p : ℕ).Prime] (hpSigma : (p : ℕ) ∈ sigma)
  (q : ℕ) [CharP k q] (hpq : (p : ℕ) ≠ q)

local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (ξ F₁ Ω₁ ≫ p₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (ξ F₂ Ω₂ ≫ p₂)
local notation "d₁" => genericFirstSourceArithmeticDegree k F₁ (j₁ ≫ c₁) p₁
local notation "d₂" => genericFirstSourceArithmeticDegree k F₂ (j₂ ≫ c₂) p₂
local notation "v₁" => genericSourcePlaceEquiv c₁ j₁ p₁ hp₁
local notation "v₂" => genericSourcePlaceEquiv c₂ j₂ p₂ hp₂
local notation "m₁" => genericSourceBoundaryModulus c₁ j₁ p₁ hp₁
local notation "m₂" => genericSourceBoundaryModulus c₂ j₂ p₂ hp₂
local notation "ι₁" => genericSourceDegreeFirstEquiv p₁ k κ (j₁ ≫ c₁) hp₁
local notation "ι₂" => genericSourceDegreeFirstEquiv p₂ k κ (j₂ ≫ c₂) hp₂
local notation "hker₁" =>
  (Eq.symm (genericSourceArithmeticDegree_ker_commonClosure p₁ k κ (j₁ ≫ c₁) hp₁))
local notation "hker₂" =>
  (Eq.symm (genericSourceArithmeticDegree_ker_commonClosure p₂ k κ (j₂ ≫ c₂) hp₂))

variable
  (e : ArithmeticQuotient sigma (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
      (ξ F₁(SeparableClosure F₁) ≫ p₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
      (ξ F₂(SeparableClosure F₂) ≫ p₂)).toMonoidHom.ker)
  (he : ∀ x, arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
      (ξ F₂(SeparableClosure F₂) ≫ p₂)) (e x) =
    arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
      (ξ F₁(SeparableClosure F₁) ≫ p₁)) x)

local notation "eκ" => firstEquivOfMarked sigma π₁ π₂ e he

local notation "πc₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (@AlgebraicGeometry.Scheme.genericExtensionMorphism U₁ inferInstance Ω₁ inferInstance
    (EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ Ω₁))
local notation "πc₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (@AlgebraicGeometry.Scheme.genericExtensionMorphism U₂ inferInstance Ω₂ inferInstance
    (EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ Ω₂))
local notation "M₁" => sourceGenericPointMixedEquiv p₁ k κ (j₁ ≫ c₁) sigma
local notation "M₂" => sourceGenericPointMixedEquiv p₂ k κ (j₂ ≫ c₂) sigma
local notation "A₁" => sourceGenericPointFirstEquiv p₁ k κ (j₁ ≫ c₁)
local notation "A₂" => sourceGenericPointFirstEquiv p₂ k κ (j₂ ≫ c₂)
local notation "eC" => genericCanonicalMarkedEquiv k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e

local notation "heC" => genericCanonicalMarked_over_base
  k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e he

local notation "eκC" => firstEquivOfMarked sigma πc₁ πc₂ eC heC

local notation "eD" => genericMarkedDegreeFirstEquivOfSigma k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma e he

variable
  (hhyperbolic₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperbolic₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original closed-point correspondence reconstructed from the
supplied-source map, after its actual generic-point comparison. -/
def genericMarkedClosedBaseEquivOfSigma : closedPoints C₁ ≃ closedPoints C₂ := by
  let _ : Algebra U₁.functionField Ω₁ :=
    EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ Ω₁
  let _ : IsSepClosure U₁.functionField Ω₁ :=
    EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₁ Ω₁
  let _ : Algebra U₂.functionField Ω₂ :=
    EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ Ω₂
  let _ : IsSepClosure U₂.functionField Ω₂ :=
    EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₂ Ω₂
  exact closedBaseEquivOfMarkedSigma
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq eC heC hhyperbolic₁ hhyperbolic₂

local notation "eX" => genericMarkedClosedBaseEquivOfSigma
  k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂
local notation "pointMap" => firstCoverClosedPointEquivOfMarkedSigma
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq eC heC hhyperbolic₁ hhyperbolic₂
local notation "canonicalBoundary" => closedBaseEquivOfMarkedSigma_boundary
  k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq eC heC hhyperbolic₁ hhyperbolic₂

omit [Algebra k F₁] [Algebra k F₂] in
include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The recovered supplied-source closed-point map preserves the actual
open boundary of the original compactifications. -/
theorem genericMarkedClosedBaseEquivOfSigma_boundary (x : closedPoints C₁) :
    x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂ := by
  let _ : Algebra U₁.functionField Ω₁ :=
    EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ Ω₁
  let _ : IsSepClosure U₁.functionField Ω₁ :=
    EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₁ Ω₁
  let _ : Algebra U₂.functionField Ω₂ :=
    EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ Ω₂
  let _ : IsSepClosure U₂.functionField Ω₂ :=
    EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₂ Ω₂
  exact canonicalBoundary x

local notation "hboundary" => genericMarkedClosedBaseEquivOfSigma_boundary
  k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂

omit [Algebra k F₁] [Algebra k F₂] in
include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- A concretely supplied point equivalence intertwining the same native
first map induces exactly the recovered original closed-point map. Its
canonical-coordinate equivariance follows from the proved first square. -/
theorem genericMarkedClosedBaseEquivOfSigma_base_of_equivariant :
    let _ : Algebra U₁.functionField Ω₁ :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ Ω₁
    let _ : IsSepClosure U₁.functionField Ω₁ :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₁ Ω₁
    let _ : Algebra U₂.functionField Ω₂ :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ Ω₂
    let _ : IsSepClosure U₂.functionField Ω₂ :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₂ Ω₂
    ∀ (F : FirstCoverClosedPoint j₁ Ω₁ πc₁ ≃ FirstCoverClosedPoint j₂ Ω₂ πc₂)
    (_ : ∀ (g : ArithmeticFirstQuotient (π₁).toMonoidHom.ker)
      (z : FirstCoverClosedPoint j₁ Ω₁ πc₁),
      F (A₁ g • z) = A₂ (eκ g) • F z)
    (z : FirstCoverClosedPoint j₁ Ω₁ πc₁),
    eX (firstCoverClosedPointBase j₁ Ω₁ πc₁ z) =
      firstCoverClosedPointBase j₂ Ω₂ πc₂ (F z) := by
  intro firstNativeAlgebra firstNativeClosure secondNativeAlgebra secondNativeClosure F hF z
  have hcanonical (g : ArithmeticFirstQuotient (πc₁).toMonoidHom.ker)
      (z : FirstCoverClosedPoint j₁ Ω₁ πc₁) : F (g • z) = eκC g • F z := by
    obtain ⟨a, rfl⟩ := (A₁).surjective g
    rw [← genericCanonicalMarked_first k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e he]
    exact hF a z
  have hsame := firstCoverClosedPointEquiv_eq_of_equivariant
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq eC heC
      hhyperbolic₁ hhyperbolic₂ F hcanonical
  rw [genericMarkedClosedBaseEquivOfSigma, closedBaseEquivOfMarkedSigma_base]
  exact congrArg (firstCoverClosedPointBase j₂ Ω₂ πc₂)
    (congrArg (fun E : FirstCoverClosedPoint j₁ Ω₁ πc₁ ≃
      FirstCoverClosedPoint j₂ Ω₂ πc₂ => E z) hsame).symm

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- One original lift and its uniquely reconstructed target provide
actual normalization primes at the actual corresponding places. Their
full inertia and decomposition images agree under the same native first
map, with no additional local reconstruction assumptions. -/
theorem genericMarkedDegreeFirstEquivOfSigma_localGroups (x : closedPoints C₁) :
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
  let _ : Algebra U₁.functionField Ω₁ :=
    EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ Ω₁
  let _ : IsSepClosure U₁.functionField Ω₁ :=
    EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₁ Ω₁
  let _ : Algebra U₂.functionField Ω₂ :=
    EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ Ω₂
  let _ : IsSepClosure U₂.functionField Ω₂ :=
    EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₂ Ω₂
  obtain ⟨z, rfl⟩ := firstCoverClosedPointBase_surjective j₁ Ω₁ πc₁ x
  rw [genericMarkedClosedBaseEquivOfSigma, closedBaseEquivOfMarkedSigma_base]
  obtain ⟨Q₁, hQ₁, hD₁, hI₁⟩ :=
    firstCoverNormalizationPoint_exists_suppliedPlaceSourceGroups k κ c₁ j₁ p₁ hp₁
      (EtaleFundamentalGroups.genericFieldSourceClosure_point p₁ Ω₁) z.val z.property
  obtain ⟨Q₂, hQ₂, hD₂, hI₂⟩ :=
    firstCoverNormalizationPoint_exists_suppliedPlaceSourceGroups k κ c₂ j₂ p₂ hp₂
      (EtaleFundamentalGroups.genericFieldSourceClosure_point p₂ Ω₂)
        (pointMap z).val (pointMap z).property
  have hI := firstCoverClosedPointMapOfMarkedSigma_inertia
    k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq eC heC hhyperbolic₁ hhyperbolic₂ z
  have hD :
      (MulAction.stabilizer (ArithmeticFirstQuotient (πc₁).toMonoidHom.ker) z.val).map
        (eκC).toMonoidHom =
      MulAction.stabilizer (ArithmeticFirstQuotient (πc₂).toMonoidHom.ker)
        (pointMap z).val :=
    firstCoverClosedPointMapOfMarkedSigma_decomposition
      k κ Ω₁ Ω₂ c₁ c₂ j₁ j₂ sigma p hpSigma q hpq eC heC hhyperbolic₁ hhyperbolic₂ z
  rw [hI₁, hI₂] at hI
  rw [hD₁, hD₂] at hD
  have recover (H : Subgroup π₁ᵉᵗ(ξ F₁ Ω₁ ≫ p₁))
      (J : Subgroup π₁ᵉᵗ(ξ F₂ Ω₂ ≫ p₂))
      (hHJ :
        (H.map ((arithmeticFirstMk (πc₁).toMonoidHom.ker).toMonoidHom.comp
          (sourceGenericPointGroupEquiv p₁).toMonoidHom)).map (eκC).toMonoidHom =
        J.map ((arithmeticFirstMk (πc₂).toMonoidHom.ker).toMonoidHom.comp
          (sourceGenericPointGroupEquiv p₂).toMonoidHom)) :
      (H.map (arithmeticFirstMk (d₁).toMonoidHom.ker).toMonoidHom).map (eD).toMonoidHom =
        J.map (arithmeticFirstMk (d₂).toMonoidHom.ker).toMonoidHom := by
    apply arithmeticFirstEquivRelabel_subgroup_image hker₁ hker₂ eκ H J
    apply subgroup_map_of_comparison (eκ).toMulEquiv (A₁).toMulEquiv (A₂).toMulEquiv
      (eκC).toMulEquiv
      (genericCanonicalMarked_first k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma e he)
    rw [sourceGenericPointFirstEquiv_subgroup, sourceGenericPointFirstEquiv_subgroup]
    exact hHJ
  refine ⟨⟨Q₁, hQ₁⟩, ⟨Q₂, hQ₂⟩, ?_, ?_⟩
  · exact recover _ _ hI
  · exact recover _ _ hD

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The reconstructed native first map carries the full original inertia image
to the target image, with the identity as conjugator. -/
theorem genericMarkedInertiaConjugacy (x : closedPoints C₁) :
    ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
      (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
      (b : ArithmeticFirstQuotient (d₂).toMonoidHom.ker),
      (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
        (arithmeticFirstMk (d₁).toMonoidHom.ker).toMonoidHom).map (eD).toMonoidHom) =
      ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
        (arithmeticFirstMk (d₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom := by
  obtain ⟨Q₁, Q₂, hI, -⟩ := genericMarkedDegreeFirstEquivOfSigma_localGroups k κ c₁ c₂ j₁ j₂ p₁ hp₁
    p₂ hp₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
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
/-- The reconstructed native first map carries the full original decomposition
image to the target image, with the identity as conjugator. -/
theorem genericMarkedDecompositionConjugacy (x : closedPoints C₁) :
    ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
      (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
      (b : ArithmeticFirstQuotient (d₂).toMonoidHom.ker),
      (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
        (arithmeticFirstMk (d₁).toMonoidHom.ker).toMonoidHom).map (eD).toMonoidHom) =
      ((placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range.map
        (arithmeticFirstMk (d₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom := by
  obtain ⟨Q₁, Q₂, -, hD⟩ := genericMarkedDegreeFirstEquivOfSigma_localGroups k κ c₁ c₂ j₁ j₂ p₁ hp₁
    p₂ hp₂ sigma p hpSigma q hpq e he hhyperbolic₁ hhyperbolic₂ x
  refine ⟨Q₁, Q₂, 1, ?_⟩
  have hconj : (MulAut.conj (1 : ArithmeticFirstQuotient (d₂).toMonoidHom.ker)).toMonoidHom =
      MonoidHom.id _ := by
    apply MonoidHom.ext
    intro g
    change 1 * g * 1⁻¹ = g
    rw [one_mul, inv_one, mul_one]
  rw [hconj, Subgroup.map_id]
  exact hD

local notation "hI" =>
  genericMarkedInertiaConjugacy k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq e he
    hhyperbolic₁ hhyperbolic₂
local notation "hD" =>
  genericMarkedDecompositionConjugacy k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq e he
    hhyperbolic₁ hhyperbolic₂
local notation "hdegree" =>
  genericMarkedDegreeFirstEquivOfSigma_over_base k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma e he

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original function-field places supplied by the same reconstructed
closed-base correspondence. -/
def genericMarkedRayPlaceEquivOfSigma : Place k F₁ ≃ Place k F₂ :=
  genericFirstPlaceEquiv c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX

local notation "eV" =>
  genericMarkedRayPlaceEquivOfSigma k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq e he
    hhyperbolic₁ hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The original center is retained by the actual place correspondence. -/
theorem genericMarkedRayPlaceEquivOfSigma_apply (x : closedPoints C₁) :
    eV (v₁ x) = v₂ (eX x) :=
  genericFirstPlaceEquiv_apply c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX x

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same recovered place correspondence preserves the actual reduced
boundary coefficient at every original source place. -/
theorem genericMarkedRayPlaceEquivOfSigma_modulus (v : Place k F₁) :
    m₂ (eV v) = m₁ v :=
  genericFirstPlaceEquiv_modulus c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX hboundary v

variable [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁]
  [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
  [FunctionField k F₂] [HasPrincipalDivisors k F₂]

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual native ray isomorphism induced by the original mixed map;
all local images used to construct it have already been recovered. -/
def genericMarkedRayEquivOfSigma :
    (localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) ≃ₜ*
      (localAbsoluteAbelianProfinite F₂ ⧸ FunctionField.RayClass.artinRaySubgroup m₂) :=
  genericFirstRayEquiv c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ rfl eX eD hboundary hI

local notation "γ" =>
  genericMarkedRayEquivOfSigma k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq e he hhyperbolic₁
    hhyperbolic₂

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The ray isomorphism is induced by the full arithmetic abelianization
map of the same original marked mixed isomorphism. -/
theorem genericMarkedRayEquivOfSigma_abelian
    (a : TopologicalAbelianization π₁ᵉᵗ(ξ F₁ Ω₁ ≫ p₁)) :
    γ (genericBoundaryRayAbelianHom c₁ j₁ p₁ hp₁ a) =
      genericBoundaryRayAbelianHom c₂ j₂ p₂ hp₂
        (arithmeticAbelianEquivOfMarked sigma π₁ π₂ e he a) := by
  have h := genericFirstRayEquiv_abelian c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ rfl eX eD hboundary hI a
  rw [genericMarkedDegreeFirstEquivOfSigma_abelian] at h
  exact h

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The actual ray map preserves normalized arithmetic degree. -/
theorem genericMarkedRayEquivOfSigma_degree
    (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) :
    FunctionField.RayClass.rayAbelianDegree m₂ (γ g) =
      FunctionField.RayClass.rayAbelianDegree m₁ g :=
  genericFirstRayEquiv_degree c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ rfl eX eD hboundary hI hdegree g

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The exact original closed local Artin images are carried to each
other by the same ray map, in both directions. -/
theorem genericMarkedRayEquivOfSigma_localClosure (v : Place k F₁)
    (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) :
    g ∈ (FunctionField.RayClass.localRayAbsoluteArtin m₁ v).range.topologicalClosure ↔
      γ g ∈ (FunctionField.RayClass.localRayAbsoluteArtin m₂ (eV v)).range.topologicalClosure :=
  genericFirstRayEquiv_localClosure c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ rfl eX eD hboundary hI hD v g

section StructureTransport

variable (r₁ : U₁ ⟶ Spec (.of k)) (r₂ : U₂ ⟶ Spec (.of k))
  (hr₁ : j₁ ≫ c₁ = r₁) (hr₂ : j₂ ≫ c₂ = r₂)

local notation "πr₁" => arithmeticFundamentalGroupHom k κ r₁ (ξ F₁ Ω₁ ≫ p₁)
local notation "πr₂" => arithmeticFundamentalGroupHom k κ r₂ (ξ F₂ Ω₂ ≫ p₂)

variable
  (er : ArithmeticQuotient sigma (arithmeticFundamentalGroupHom k κ r₁
      (ξ F₁(SeparableClosure F₁) ≫ p₁)).toMonoidHom.ker ≃ₜ*
    ArithmeticQuotient sigma (arithmeticFundamentalGroupHom k κ r₂
      (ξ F₂(SeparableClosure F₂) ≫ p₂)).toMonoidHom.ker)
  (her : ∀ z, arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ r₂
      (ξ F₂(SeparableClosure F₂) ≫ p₂)) (er z) =
    arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ r₁
      (ξ F₁(SeparableClosure F₁) ≫ p₁)) z)
  (hhyperR₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ))
  (hhyperR₂ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

include hpSigma hpq hr₁ hr₂ hhyperR₁ hhyperR₂ in
/-- The generic closed-point map for a marking supplied over the same structural maps. -/
noncomputable def genericMarkedClosedBaseEquivOfSigma_of_structure_eq :
    closedPoints C₁ ≃ closedPoints C₂ := by
  subst r₁
  subst r₂
  exact genericMarkedClosedBaseEquivOfSigma k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma p hpSigma q hpq
    er her hhyperR₁ hhyperR₂

local notation "eXr" => genericMarkedClosedBaseEquivOfSigma_of_structure_eq
  k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma p hpSigma q hpq r₁ r₂ hr₁ hr₂ er her hhyperR₁ hhyperR₂
local notation "eVr" => genericFirstPlaceEquiv c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eXr

omit [Algebra k F₁] [Algebra k F₂] [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁] [Algebra (RatFunc k) F₂]
  [IsScalarTower k (RatFunc k) F₂] [FunctionField k F₂] [HasPrincipalDivisors k F₂] in
include hpSigma hpq hhyperR₁ hhyperR₂ in
/-- The same closed-point map preserves the boundary in the supplied structural coordinates. -/
theorem genericMarkedClosedBaseEquivOfSigma_boundary_of_structure_eq (x : closedPoints C₁) :
    x.val ∉ Set.range j₁ ↔ (eXr x).val ∉ Set.range j₂ := by
  subst r₁
  subst r₂
  exact genericMarkedClosedBaseEquivOfSigma_boundary k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma p hpSigma q hpq
    er her hhyperR₁ hhyperR₂ x

local notation "πcr₁" => arithmeticFundamentalGroupHom k κ r₁
  (@AlgebraicGeometry.Scheme.genericExtensionMorphism U₁ inferInstance Ω₁ inferInstance
    (EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ Ω₁))
local notation "πcr₂" => arithmeticFundamentalGroupHom k κ r₂
  (@AlgebraicGeometry.Scheme.genericExtensionMorphism U₂ inferInstance Ω₂ inferInstance
    (EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ Ω₂))
local notation "Ar₁" => sourceGenericPointFirstEquiv p₁ k κ r₁
local notation "Ar₂" => sourceGenericPointFirstEquiv p₂ k κ r₂
local notation "erFirst" => firstEquivOfMarked sigma πr₁ πr₂ er her

omit [Algebra k F₁] [Algebra k F₂] [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
  [FunctionField k F₁] [HasPrincipalDivisors k F₁] [Algebra (RatFunc k) F₂]
  [IsScalarTower k (RatFunc k) F₂] [FunctionField k F₂] [HasPrincipalDivisors k F₂] in
include hpSigma hpq hhyperR₁ hhyperR₂ in
/-- The closed-point comparison in the supplied structural coordinates. -/
theorem genericMarkedClosedBaseEquivOfSigma_base_of_equivariant_of_structure_eq :
    let _ : Algebra U₁.functionField Ω₁ :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₁ Ω₁
    let _ : IsSepClosure U₁.functionField Ω₁ :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₁ Ω₁
    let _ : Algebra U₂.functionField Ω₂ :=
      EtaleFundamentalGroups.genericFieldSourceClosureAlgebra p₂ Ω₂
    let _ : IsSepClosure U₂.functionField Ω₂ :=
      EtaleFundamentalGroups.genericFieldSourceClosure_isSepClosure p₂ Ω₂
    ∀ (F : FirstCoverClosedPoint j₁ Ω₁ πcr₁ ≃ FirstCoverClosedPoint j₂ Ω₂ πcr₂)
    (_ : ∀ (g : ArithmeticFirstQuotient (πr₁).toMonoidHom.ker)
      (z : FirstCoverClosedPoint j₁ Ω₁ πcr₁),
      F (Ar₁ g • z) = Ar₂ (erFirst g) • F z)
    (z : FirstCoverClosedPoint j₁ Ω₁ πcr₁),
    eXr (firstCoverClosedPointBase j₁ Ω₁ πcr₁ z) =
      firstCoverClosedPointBase j₂ Ω₂ πcr₂ (F z) := by
  subst r₁
  subst r₂
  exact genericMarkedClosedBaseEquivOfSigma_base_of_equivariant
    k κ c₁ c₂ j₁ j₂ p₁ p₂ sigma p hpSigma q hpq er her hhyperR₁ hhyperR₂

include hpSigma hpq hr₁ hr₂ hhyperR₁ hhyperR₂ in
/-- The generic ray map for a marking supplied over the same structural maps. -/
noncomputable def genericMarkedRayEquivOfSigma_of_structure_eq :
    (localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) ≃ₜ*
      (localAbsoluteAbelianProfinite F₂ ⧸ FunctionField.RayClass.artinRaySubgroup m₂) := by
  subst r₁
  subst r₂
  exact genericMarkedRayEquivOfSigma k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq
    er her hhyperR₁ hhyperR₂

local notation "γr" => genericMarkedRayEquivOfSigma_of_structure_eq
  k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq r₁ r₂ hr₁ hr₂ er her hhyperR₁ hhyperR₂

include hpSigma hpq hhyperR₁ hhyperR₂ in
/-- The ray map in the supplied structural coordinates induces the same abelianized map. -/
theorem genericMarkedRayEquivOfSigma_abelian_of_structure_eq
    (a : TopologicalAbelianization π₁ᵉᵗ(ξ F₁ Ω₁ ≫ p₁)) :
    γr (genericBoundaryRayAbelianHom c₁ j₁ p₁ hp₁ a) =
      genericBoundaryRayAbelianHom c₂ j₂ p₂ hp₂
        (arithmeticAbelianEquivOfMarked sigma πr₁ πr₂ er her a) := by
  subst r₁
  subst r₂
  exact genericMarkedRayEquivOfSigma_abelian k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq
    er her hhyperR₁ hhyperR₂ a

include hpSigma hpq hhyperR₁ hhyperR₂ in
/-- The same ray map preserves normalized arithmetic degree in these coordinates. -/
theorem genericMarkedRayEquivOfSigma_degree_of_structure_eq
    (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) :
    FunctionField.RayClass.rayAbelianDegree m₂ (γr g) =
      FunctionField.RayClass.rayAbelianDegree m₁ g := by
  subst r₁
  subst r₂
  exact genericMarkedRayEquivOfSigma_degree k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq
    er her hhyperR₁ hhyperR₂ g

include hpSigma hpq hhyperR₁ hhyperR₂ in
/-- The same ray map carries the closed local Artin images at the corresponding places. -/
theorem genericMarkedRayEquivOfSigma_localClosure_of_structure_eq (v : Place k F₁)
    (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) :
    g ∈ (FunctionField.RayClass.localRayAbsoluteArtin m₁ v).range.topologicalClosure ↔
      γr g ∈
        (FunctionField.RayClass.localRayAbsoluteArtin m₂ (eVr v)).range.topologicalClosure := by
  subst r₁
  subst r₂
  exact genericMarkedRayEquivOfSigma_localClosure
    k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq er her hhyperR₁ hhyperR₂ v g

end StructureTransport

variable (x₀ x₁ : closedPoints C₁) (hneq : x₀ ≠ x₁)
  (hx₀ : x₀.val ∉ Set.range j₁) (hx₁ : x₁.val ∉ Set.range j₁)

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Multiplication on the original units reconstructed from this ray
map, with two actual distinct omitted points as reciprocity anchors. -/
def genericMarkedReconstructedFunctionUnitsOfSigma : F₁ˣ ≃* F₂ˣ :=
  genericFirstReconstructedFunctionUnits c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ rfl eX eD hboundary hI hD hdegree
    x₀ x₁ hneq hx₀ hx₁

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same reconstructed multiplication on the actual original
function fields, including zero. -/
def genericMarkedReconstructedFunctionOfSigma : F₁ ≃* F₂ :=
  genericFirstReconstructedFunction c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ rfl eX eD hboundary hI hD hdegree
    x₀ x₁ hneq hx₀ hx₁

local notation "φ" =>
  genericMarkedReconstructedFunctionOfSigma k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma q hpq e he
    hhyperbolic₁ hhyperbolic₂
    x₀ x₁ hneq hx₀ hx₁

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Extending the reconstructed unit map to zero keeps every original
unit and its original multiplicative reconstruction. -/
theorem genericMarkedReconstructedFunctionOfSigma_apply_units (a : F₁ˣ) :
    φ (a : F₁) =
      (genericMarkedReconstructedFunctionUnitsOfSigma k κ c₁ c₂ j₁ j₂ p₁ hp₁ p₂ hp₂ sigma p hpSigma
        q hpq e he hhyperbolic₁ hhyperbolic₂
          x₀ x₁ hneq hx₀ hx₁ a : F₂) :=
  genericFirstReconstructedFunction_apply_units c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ rfl eX eD hboundary hI hD
    hdegree
    x₀ x₁ hneq hx₀ hx₁ a

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- The same original multiplicative map preserves every normalized
integer order at the actual recovered place. -/
theorem genericMarkedReconstructedFunctionOfSigma_order (a : F₁) (v : Place k F₁) :
    (eV v).ord (φ a) = v.ord a :=
  genericFirstReconstructedFunction_order c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ rfl eX eD hboundary hI hD
    hdegree
    x₀ x₁ hneq hx₀ hx₁ a v

include hpSigma hpq hhyperbolic₁ hhyperbolic₂ in
/-- Full principal units at every actual omitted point are preserved
by this same original multiplication. -/
theorem genericMarkedReconstructedFunctionOfSigma_boundary (a : F₁) (x : closedPoints C₁)
    (hx : x.val ∉ Set.range j₁) :
    (v₂ (eX x)).HasValue (φ a) 1 ↔ (v₁ x).HasValue a 1 :=
  genericFirstReconstructedFunction_boundary c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ rfl eX eD hboundary hI hD
    hdegree
    x₀ x₁ hneq hx₀ hx₁ a x hx

end AnabelianGeometry.FiniteField
