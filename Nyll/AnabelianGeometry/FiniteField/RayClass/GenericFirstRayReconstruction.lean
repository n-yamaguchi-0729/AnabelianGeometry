/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.GenericSourceRayTransport
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.OriginalRayLocalImages
public import Nyll.ProCGroups.Abelian.FirstQuotientConjugacy
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayReconstruction
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.GenericSourceMarkedCoordinates
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.OriginalArithmeticDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinRamification
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation

/-!
# Ray reconstruction in actual generic source fields

The input is a marked isomorphism of the original first quotients, a
boundary-preserving correspondence of the actual closed points, and the
recovered conjugacy classes of the original normalization inertia and
decomposition images in those first quotients.

The actual full arithmetic abelianizations, boundary-wild quotients, ray
isomorphism, arithmetic degree, and closed local Artin images are all
derived from this same input. Auxiliary normalization primes may be
chosen independently: their original abelian images are the same, and
first-quotient conjugation disappears under the proved comparison.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory LocalClassFieldTheory TopologicalSpace
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

attribute [local instance] Inertia.normalizationCommAlgGaloisAction
  FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

/-- The kernel of a continuous homomorphism from a compact group to a Hausdorff group is compact. -/
theorem compactContinuousKernel
    {P A : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group A] [TopologicalSpace A] [T2Space A] (π : P →ₜ* A) :
    CompactSpace π.toMonoidHom.ker := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {g : P | π g = 1}
  exact (isClosed_eq π.continuous_toFun continuous_const).isCompact

attribute [local instance] compactContinuousKernel

private theorem twoSupportPoints {ι : Type*} (m : ι →₀ ℕ) (v w : ι)
    (hvw : v ≠ w) (hv : m v ≠ 0) (hw : m w ≠ 0) :
    m ≠ 0 ∧ ∀ x : ι, ∃ y : ι, y ≠ x ∧ m y ≠ 0 := by
  classical
  constructor
  · intro hm
    exact hv (congrArg (fun n : ι →₀ ℕ => n v) hm)
  · intro x
    by_cases hx : v = x
    · exact ⟨w, fun hwx => hvw (hx.trans hwx.symm), hw⟩
    · exact ⟨v, hx, hv⟩

/-- The original arithmetic degree with the constant algebra induced by the
specified source field inclusion into its native separable closure. -/
def genericFirstSourceArithmeticDegree
    (k F : Type u) [Field k] [Finite k] [Field F] [Algebra k F]
    {U : Scheme.{u}} [IsIntegral U]
    (f : U ⟶ Spec (.of k)) (p : Spec (.of F) ⟶ U) :
    π₁ᵉᵗ(ξ F (SeparableClosure F) ≫ p) →ₜ* ClassFormation.ZHatMul := by
  let _ : Algebra k (SeparableClosure F) := sourceConstantAlgebra (k := k) (F := F)
  let _ : IsScalarTower k F (SeparableClosure F) := IsScalarTower.of_algebraMap_eq' rfl
  exact originalArithmeticDegree k F (SeparableClosure F) f p

section SingleBoundarySupport

variable {k F : Type u} [Field k] [Finite k] [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] [HasPrincipalDivisors k F]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]
  (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]
  (hp : p ≫ (j ≫ c) = Spec.map (CommRingCat.ofHom (algebraMap k F)))

omit [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] [HasPrincipalDivisors k F] in
/-- Two distinct omitted points supply the two actual ray support anchors
in the specified generic field. -/
theorem genericBoundaryPairData (x y : closedPoints X) (hxy : x ≠ y)
    (hx : x.val ∉ Set.range j) (hy : y.val ∉ Set.range j) :
    Inertia.genericSourceBoundaryModulus c j p hp ≠ 0 ∧
      ∀ v : Place k F, ∃ w : Place k F,
        w ≠ v ∧ Inertia.genericSourceBoundaryModulus c j p hp w ≠ 0 := by
  have hx' : Inertia.genericSourceBoundaryModulus c j p hp
      (Inertia.genericSourcePlaceEquiv c j p hp x) = 1 :=
    (Inertia.genericSourceBoundaryModulus_eq_one_iff c j p hp _).mpr
      ((Inertia.genericSourcePlaceEquiv_mem_boundary_iff c j p hp x).mpr hx)
  have hy' : Inertia.genericSourceBoundaryModulus c j p hp
      (Inertia.genericSourcePlaceEquiv c j p hp y) = 1 :=
    (Inertia.genericSourceBoundaryModulus_eq_one_iff c j p hp _).mpr
      ((Inertia.genericSourcePlaceEquiv_mem_boundary_iff c j p hp y).mpr hy)
  apply twoSupportPoints (Inertia.genericSourceBoundaryModulus c j p hp)
    (Inertia.genericSourcePlaceEquiv c j p hp x) (Inertia.genericSourcePlaceEquiv c j p hp y)
    (fun h => hxy ((Inertia.genericSourcePlaceEquiv c j p hp).injective h))
  · rw [hx']
    exact Nat.one_ne_zero
  · rw [hy']
    exact Nat.one_ne_zero

end SingleBoundarySupport

section TwoOriginalCurves

variable {k₁ k₂ F₁ F₂ : Type u}
  [Field k₁] [Finite k₁] [Field k₂] [Finite k₂]
  [Field F₁] [Algebra k₁ F₁] [Field F₂] [Algebra k₂ F₂]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k₁)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁]
  (p₁ : Spec (.of F₁) ⟶ U₁) [IsDominant p₁] [IsPreimmersion p₁]
  (hp₁ : p₁ ≫ (j₁ ≫ c₁) = Spec.map (CommRingCat.ofHom (algebraMap k₁ F₁)))
  (c₂ : X₂ ⟶ Spec (.of k₂)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂]
  (p₂ : Spec (.of F₂) ⟶ U₂) [IsDominant p₂] [IsPreimmersion p₂]
  (hp₂ : p₂ ≫ (j₂ ≫ c₂) = Spec.map (CommRingCat.ofHom (algebraMap k₂ F₂)))

local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "Π₁" => π₁ᵉᵗ(ξ F₁ Ω₁ ≫ p₁)
local notation "Π₂" => π₁ᵉᵗ(ξ F₂ Ω₂ ≫ p₂)
local notation "v₁" => Inertia.genericSourcePlaceEquiv c₁ j₁ p₁ hp₁
local notation "v₂" => Inertia.genericSourcePlaceEquiv c₂ j₂ p₂ hp₂
local notation "m₁" => Inertia.genericSourceBoundaryModulus c₁ j₁ p₁ hp₁
local notation "m₂" => Inertia.genericSourceBoundaryModulus c₂ j₂ p₂ hp₂
local notation "Ab" => TopologicalAbelianization.mk

local notation "π₁" => genericFirstSourceArithmeticDegree k₁ F₁ (j₁ ≫ c₁) p₁
local notation "π₂" => genericFirstSourceArithmeticDegree k₂ F₂ (j₂ ≫ c₂) p₂

variable (hchar : ringChar k₁ = ringChar k₂)
  (eX : closedPoints X₁ ≃ closedPoints X₂)
  (e : ArithmeticFirstQuotient
      (genericFirstSourceArithmeticDegree k₁ F₁ (j₁ ≫ c₁) p₁).toMonoidHom.ker ≃ₜ*
    ArithmeticFirstQuotient
      (genericFirstSourceArithmeticDegree k₂ F₂ (j₂ ≫ c₂) p₂).toMonoidHom.ker)
  (hboundary : ∀ x : closedPoints X₁,
    x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)

local notation "α" =>
  arithmeticAbelianEquivOfFirst (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)) (MonoidHom.ker
    (ContinuousMonoidHom.toMonoidHom π₂)) e

/-- The actual closed-point correspondence gives the correspondence of
the original function-field places through the proved original models. -/
def genericFirstPlaceEquiv : Place k₁ F₁ ≃ Place k₂ F₂ :=
  (v₁).symm.trans (eX.trans v₂)

omit [Finite k₁] [Finite k₂] [IsNormalIntegral U₁] [IsNormalIntegral U₂] in
/-- The place correspondence retains the specified original closed points. -/
theorem genericFirstPlaceEquiv_apply (x : closedPoints X₁) :
    genericFirstPlaceEquiv c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX (v₁ x) = v₂ (eX x) := by
  change v₂ (eX ((v₁).symm (v₁ x))) = _
  rw [Equiv.symm_apply_apply]

omit [Finite k₁] [Finite k₂] [IsNormalIntegral U₁] [IsNormalIntegral U₂] in
include hboundary in
/-- The reduced boundary modulus is carried to the original reduced
boundary modulus, because the actual omitted points correspond. -/
theorem genericFirstPlaceEquiv_modulus (v : Place k₁ F₁) :
    m₂ (genericFirstPlaceEquiv c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX v) = m₁ v := by
  classical
  obtain ⟨x, rfl⟩ := (v₁).surjective v
  rw [genericFirstPlaceEquiv_apply, Inertia.genericSourceBoundaryModulus_apply,
    Inertia.genericSourceBoundaryModulus_apply]
  have hmem : v₂ (eX x) ∈ Inertia.genericSourceBoundaryPlaces c₂ j₂ p₂ hp₂ ↔
      v₁ x ∈ Inertia.genericSourceBoundaryPlaces c₁ j₁ p₁ hp₁ :=
    (Inertia.genericSourcePlaceEquiv_mem_boundary_iff c₂ j₂ p₂ hp₂ (eX x)).trans
      ((hboundary x).symm.trans (Inertia.genericSourcePlaceEquiv_mem_boundary_iff c₁ j₁ p₁ hp₁
        x).symm)
  rw [propext hmem]

variable [Algebra (RatFunc k₁) F₁] [IsScalarTower k₁ (RatFunc k₁) F₁]
  [FunctionField k₁ F₁] [HasPrincipalDivisors k₁ F₁]
  [Algebra (RatFunc k₂) F₂] [IsScalarTower k₂ (RatFunc k₂) F₂]
  [FunctionField k₂ F₂] [HasPrincipalDivisors k₂ F₂]

variable (hI : ∀ x : closedPoints X₁,
    ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat
        (Inertia.genericSourcePlaceEquiv c₁ j₁ p₁ hp₁ x).toValuationSubring
          (SeparableClosure F₁)))
      (Q₂ : MaximalSpectrum (normalizationCommAlgCat
        (Inertia.genericSourcePlaceEquiv c₂ j₂ p₂ hp₂ (eX x)).toValuationSubring
          (SeparableClosure F₂)))
      (b : ArithmeticFirstQuotient
        (genericFirstSourceArithmeticDegree k₂ F₂ (j₂ ≫ c₂) p₂).toMonoidHom.ker),
      let I₁ : Subgroup π₁ᵉᵗ(ξ F₁(SeparableClosure F₁) ≫ p₁) :=
        (placeFieldSourceInertiaHom (k := k₁) (F := F₁) p₁
          (Inertia.genericSourcePlaceEquiv c₁ j₁ p₁ hp₁ x) Q₁.asIdeal).toMonoidHom.range
      let I₂ : Subgroup π₁ᵉᵗ(ξ F₂(SeparableClosure F₂) ≫ p₂) :=
        (placeFieldSourceInertiaHom (k := k₂) (F := F₂) p₂
          (Inertia.genericSourcePlaceEquiv c₂ j₂ p₂ hp₂ (eX x)) Q₂.asIdeal).toMonoidHom.range
      let q₁ : π₁ᵉᵗ(ξ F₁(SeparableClosure F₁) ≫ p₁) →* ArithmeticFirstQuotient
          (genericFirstSourceArithmeticDegree k₁ F₁ (j₁ ≫ c₁) p₁).toMonoidHom.ker :=
        (arithmeticFirstMk
          (genericFirstSourceArithmeticDegree k₁ F₁ (j₁ ≫ c₁) p₁).toMonoidHom.ker).toMonoidHom
      let q₂ : π₁ᵉᵗ(ξ F₂(SeparableClosure F₂) ≫ p₂) →* ArithmeticFirstQuotient
          (genericFirstSourceArithmeticDegree k₂ F₂ (j₂ ≫ c₂) p₂).toMonoidHom.ker :=
        (arithmeticFirstMk
          (genericFirstSourceArithmeticDegree k₂ F₂ (j₂ ≫ c₂) p₂).toMonoidHom.ker).toMonoidHom
      (I₁.map q₁).map e.toMulEquiv.toMonoidHom =
        (I₂.map q₂).map (MulAut.conj b).toMonoidHom)

omit [IsNormalIntegral U₁] [IsNormalIntegral U₂] in
include hI in
/-- Recovered original inertia conjugacy classes in the first quotient
give the ordinary-unit image equality used to construct the actual ray
map. Both comparisons are proved on the chosen actual normalization primes. -/
theorem genericFirstRayInertiaImages (x : closedPoints X₁) :
    ((FunctionField.RayClass.placeArtinUnitImage (v₁ x) 0).map
      (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F₁ Ω₁ p₁)).toMonoidHom).map
        (α).toMulEquiv.toMonoidHom =
    (FunctionField.RayClass.placeArtinUnitImage (v₂ (eX x)) 0).map
      (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F₂ Ω₂ p₂)).toMonoidHom := by
  obtain ⟨Q₁, Q₂, b, hb⟩ := hI x
  have : Q₁.asIdeal.IsMaximal := Q₁.isMaximal
  have : Q₂.asIdeal.IsMaximal := Q₂.isMaximal
  have : Q₁.asIdeal.LiesOver (IsLocalRing.maximalIdeal (v₁ x).toValuationSubring) :=
    normalizationCommAlgCat_liesOver_maximalIdeal Q₁.asIdeal
  have : Q₂.asIdeal.LiesOver (IsLocalRing.maximalIdeal (v₂ (eX x)).toValuationSubring) :=
    normalizationCommAlgCat_liesOver_maximalIdeal Q₂.asIdeal
  have h := arithmeticAbelianEquivOfFirst_subgroup_image_of_conjugate
    (π₁).toMonoidHom.ker (π₂).toMonoidHom.ker e
    (placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range
    (placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range ⟨b, hb⟩
  rw [placeFieldSourceInertiaHom_abelian_range p₁ (v₁ x) Q₁.asIdeal,
    placeFieldSourceInertiaHom_abelian_range p₂ (v₂ (eX x)) Q₂.asIdeal] at h
  exact h

/-- The actual ray isomorphism derived from the given first-quotient
isomorphism and the recovered original inertia conjugacy classes. -/
def genericFirstRayEquiv :
    (localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) ≃ₜ*
      (localAbsoluteAbelianProfinite F₂ ⧸ FunctionField.RayClass.artinRaySubgroup m₂) :=
  genericRayEquivOfInertia c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar α eX hboundary
    (genericFirstRayInertiaImages c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX e hI)

local notation "γ" => genericFirstRayEquiv c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI
local notation "eV" => genericFirstPlaceEquiv c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX

/-- The actual ray map is induced by the same first-quotient input on
the full original arithmetic abelianization. -/
theorem genericFirstRayEquiv_abelian (a : TopologicalAbelianization Π₁) :
    γ (genericBoundaryRayAbelianHom c₁ j₁ p₁ hp₁ a) =
      genericBoundaryRayAbelianHom c₂ j₂ p₂ hp₂ (α a) :=
  genericRayEquivOfInertia_abelian c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar α eX hboundary
    (genericFirstRayInertiaImages c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX e hI) a

variable (hD : ∀ x : closedPoints X₁,
    ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat
        (Inertia.genericSourcePlaceEquiv c₁ j₁ p₁ hp₁ x).toValuationSubring
          (SeparableClosure F₁)))
      (Q₂ : MaximalSpectrum (normalizationCommAlgCat
        (Inertia.genericSourcePlaceEquiv c₂ j₂ p₂ hp₂ (eX x)).toValuationSubring
          (SeparableClosure F₂)))
      (b : ArithmeticFirstQuotient
        (genericFirstSourceArithmeticDegree k₂ F₂ (j₂ ≫ c₂) p₂).toMonoidHom.ker),
      (((placeFieldSourceDecompositionHom p₁
          (Inertia.genericSourcePlaceEquiv c₁ j₁ p₁ hp₁ x) Q₁.asIdeal).range.map
        (arithmeticFirstMk
          (genericFirstSourceArithmeticDegree k₁ F₁ (j₁ ≫ c₁) p₁).toMonoidHom.ker).toMonoidHom).map
            e.toMulEquiv.toMonoidHom) =
      ((placeFieldSourceDecompositionHom p₂
          (Inertia.genericSourcePlaceEquiv c₂ j₂ p₂ hp₂ (eX x)) Q₂.asIdeal).range.map
        (arithmeticFirstMk
          (genericFirstSourceArithmeticDegree k₂ F₂ (j₂ ≫ c₂) p₂).toMonoidHom.ker).toMonoidHom).map
            (MulAut.conj b).toMonoidHom)

include hD in
/-- Recovered original decomposition conjugacy classes give equality of
the actual closed local ray images under the constructed ray map. -/
theorem genericFirstRayEquiv_localImage (x : closedPoints X₁) :
    ((FunctionField.RayClass.localRayAbsoluteArtin m₁ (v₁ x)).range.topologicalClosure).map
      (γ).toMulEquiv.toMonoidHom =
        (FunctionField.RayClass.localRayAbsoluteArtin m₂ (v₂ (eX x))).range.topologicalClosure := by
  obtain ⟨Q₁, Q₂, b, hb⟩ := hD x
  have : Q₁.asIdeal.IsMaximal := Q₁.isMaximal
  have : Q₂.asIdeal.IsMaximal := Q₂.isMaximal
  have : Q₁.asIdeal.LiesOver (IsLocalRing.maximalIdeal (v₁ x).toValuationSubring) :=
    normalizationCommAlgCat_liesOver_maximalIdeal Q₁.asIdeal
  have : Q₂.asIdeal.LiesOver (IsLocalRing.maximalIdeal (v₂ (eX x)).toValuationSubring) :=
    normalizationCommAlgCat_liesOver_maximalIdeal Q₂.asIdeal
  have h := arithmeticAbelianEquivOfFirst_subgroup_image_of_conjugate
    (π₁).toMonoidHom.ker (π₂).toMonoidHom.ker e
    (placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range
    (placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range ⟨b, hb⟩
  rw [← placeFieldSourceDecompositionHom_genericRay_range c₁ j₁ p₁ hp₁ (v₁ x) Q₁.asIdeal,
    ← placeFieldSourceDecompositionHom_genericRay_range c₂ j₂ p₂ hp₂ (v₂ (eX x)) Q₂.asIdeal]
  exact genericRayEquivOfInertia_subgroup c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar α eX hboundary
    (genericFirstRayInertiaImages c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX e hI)
    (placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range
    (placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range h

include hD in
/-- The actual closed-local-image membership condition for
multiplicative reconstruction follows in both directions. -/
theorem genericFirstRayEquiv_localClosure (v : Place k₁ F₁)
    (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) :
    g ∈ (FunctionField.RayClass.localRayAbsoluteArtin m₁ v).range.topologicalClosure ↔
      γ g ∈ (FunctionField.RayClass.localRayAbsoluteArtin m₂ (eV v)).range.topologicalClosure := by
  obtain ⟨x, rfl⟩ := (v₁).surjective v
  rw [genericFirstPlaceEquiv_apply]
  have himage := genericFirstRayEquiv_localImage c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI
    hD x
  constructor
  · intro hg
    rw [← himage]
    exact ⟨g, hg, rfl⟩
  · intro hg
    rw [← himage] at hg
    obtain ⟨a, ha, hag⟩ := hg
    rw [(γ).injective hag] at ha
    exact ha

section Arithmetic

variable (he : ∀ g,
    arithmeticFirstProjection (genericFirstSourceArithmeticDegree k₂ F₂ (j₂ ≫ c₂) p₂) (e g) =
      arithmeticFirstProjection (genericFirstSourceArithmeticDegree k₁ F₁ (j₁ ≫ c₁) p₁) g)

include he in
/-- The original marking of the first quotient gives preservation of
the actual normalized arithmetic ray degree. -/
theorem genericFirstRayEquiv_degree
    (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) :
    FunctionField.RayClass.rayAbelianDegree m₂ (γ g) =
      FunctionField.RayClass.rayAbelianDegree m₁ g := by
  apply genericRayEquivOfInertia_degree c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar α eX hboundary
    (genericFirstRayInertiaImages c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX e hI) _ g
  intro a
  obtain ⟨u, rfl⟩ := TopologicalAbelianization.surjective_mk Π₁ a
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (π₂).toMonoidHom.ker)
    (e (arithmeticFirstMk (π₁).toMonoidHom.ker u))
  rw [arithmeticAbelianEquivOfFirst_mk_of_first_eq (π₁).toMonoidHom.ker (π₂).toMonoidHom.ker e
    u w hw.symm, TopologicalAbelianization.lift_apply_mk,
    TopologicalAbelianization.lift_apply_mk]
  have hm := he (arithmeticFirstMk (π₁).toMonoidHom.ker u)
  rw [← hw] at hm
  exact hm

section Multiplication

variable (x₀ x₁ : closedPoints X₁) (hneq : x₀ ≠ x₁)
  (hx₀ : x₀.val ∉ Set.range j₁) (hx₁ : x₁.val ∉ Set.range j₁)

local notation "hcl" =>
  genericFirstRayEquiv_localClosure c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI hD
local notation "hdeg" =>
  genericFirstRayEquiv_degree c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI he
local notation "sourceBoundary" => genericBoundaryPairData c₁ j₁ p₁ hp₁ x₀ x₁ hneq hx₀ hx₁
local notation "targetBoundary" => genericBoundaryPairData c₂ j₂ p₂ hp₂ (eX x₀) (eX x₁)
  (fun h => hneq (Equiv.injective eX h))
  (Iff.mp (hboundary x₀) hx₀) (Iff.mp (hboundary x₁) hx₁)

/-- The original rational-function units, with multiplication, recovered
from this same marked first quotient and its recovered original local
groups. Two actual boundary points supply the local reciprocity anchors. -/
def genericFirstReconstructedFunctionUnits : F₁ˣ ≃* F₂ˣ :=
  FunctionField.RayClass.reconstructedRayFunctionUnits m₁ m₂ eV (γ).toMulEquiv hcl hdeg
    (sourceBoundary).2 (targetBoundary).2 (sourceBoundary).1 (targetBoundary).1

/-- The multiplicative map on the actual original function fields,
including zero, obtained from the same input first-quotient isomorphism. -/
def genericFirstReconstructedFunction : F₁ ≃* F₂ :=
  FunctionField.RayClass.reconstructedRayFunction m₁ m₂ eV (γ).toMulEquiv hcl hdeg
    (sourceBoundary).2 (targetBoundary).2 (sourceBoundary).1 (targetBoundary).1

/-- The extension to zero keeps the same reconstructed original unit. -/
theorem genericFirstReconstructedFunction_apply_units (f : F₁ˣ) :
    genericFirstReconstructedFunction c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI hD he
      x₀ x₁ hneq hx₀ hx₁ (f : F₁) =
    (genericFirstReconstructedFunctionUnits c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI hD he
      x₀ x₁ hneq hx₀ hx₁ f : F₂) :=
  FunctionField.RayClass.reconstructedRayFunction_apply_units m₁ m₂ eV (γ).toMulEquiv hcl hdeg
    (sourceBoundary).2 (targetBoundary).2 (sourceBoundary).1 (targetBoundary).1 f

/-- Every original place retains its exact normalized integer order
under the reconstructed multiplication. -/
theorem genericFirstReconstructedFunction_order (f : F₁) (v : Place k₁ F₁) :
    (eV v).ord (genericFirstReconstructedFunction c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI
      hD he
      x₀ x₁ hneq hx₀ hx₁ f) = v.ord f :=
  FunctionField.RayClass.reconstructedRayFunction_order m₁ m₂ eV (γ).toMulEquiv hcl hdeg
    (sourceBoundary).2 (targetBoundary).2 (sourceBoundary).1 (targetBoundary).1 f v

/-- At each actual omitted point, the full residue-value-one predicate
is retained by the same reconstructed multiplication. -/
theorem genericFirstReconstructedFunction_boundary (f : F₁) (x : closedPoints X₁)
    (hx : x.val ∉ Set.range j₁) :
    (v₂ (eX x)).HasValue
      (genericFirstReconstructedFunction c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI hD he
        x₀ x₁ hneq hx₀ hx₁ f) 1 ↔ (v₁ x).HasValue f 1 := by
  have h₁ : m₁ (v₁ x) = 1 :=
    (Inertia.genericSourceBoundaryModulus_eq_one_iff c₁ j₁ p₁ hp₁ _).mpr
      ((Inertia.genericSourcePlaceEquiv_mem_boundary_iff c₁ j₁ p₁ hp₁ x).mpr hx)
  have h₂ : m₂ (eV (v₁ x)) = 1 := by
    rw [genericFirstPlaceEquiv_modulus c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX hboundary, h₁]
  have h := FunctionField.RayClass.reconstructedRayFunction_boundary
    m₁ m₂ eV (γ).toMulEquiv hcl hdeg (sourceBoundary).2 (targetBoundary).2
    (sourceBoundary).1 (targetBoundary).1 f (v₁ x) h₁ h₂
  rw [genericFirstPlaceEquiv_apply] at h
  exact h

end Multiplication

end Arithmetic

end TwoOriginalCurves

end AnabelianGeometry.FiniteField
