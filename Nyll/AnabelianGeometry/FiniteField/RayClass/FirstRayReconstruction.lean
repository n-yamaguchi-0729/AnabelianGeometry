/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.GenericFirstRayReconstruction
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildRayTransport
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.OriginalRayLocalImages
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDecomposition
public import Nyll.ProCGroups.Abelian.FirstQuotientConjugacy
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayReconstruction
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinRamification
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation

/-!
# Original ray reconstruction from the recovered first-quotient local groups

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

attribute [local instance]
  Inertia.normalizationCommAlgGaloisAction
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  FunctionField.placeAmbientAlgebra FunctionField.placeAmbientTower

private local instance compactContinuousKernel
    {P A : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group A] [TopologicalSpace A] [T2Space A] (π : P →ₜ* A) :
    CompactSpace π.toMonoidHom.ker := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {g : P | π g = 1}
  exact (isClosed_eq π.continuous_toFun continuous_const).isCompact

section TwoOriginalCurves

variable {k₁ k₂ : Type u} [Field k₁] [Finite k₁] [Field k₂] [Finite k₂]
  {X₁ U₁ X₂ U₂ : Scheme.{u}}
  [IsIntegral X₁] [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsIntegral X₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k₁)) [SmoothOfRelativeDimension 1 c₁] [IsProper c₁]
  (j₁ : U₁ ⟶ X₁) [IsOpenImmersion j₁]
  (c₂ : X₂ ⟶ Spec (.of k₂)) [SmoothOfRelativeDimension 1 c₂] [IsProper c₂]
  (j₂ : U₂ ⟶ X₂) [IsOpenImmersion j₂]

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure U₁.functionField
local notation "Ω₂" => SeparableClosure U₂.functionField
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "hp₁" => fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁)
local notation "hp₂" => fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)
local notation "Π₁" => π₁ᵉᵗ(ξ F₁ Ω₁ ≫ p₁)
local notation "Π₂" => π₁ᵉᵗ(ξ F₂ Ω₂ ≫ p₂)
local notation "v₁" => Inertia.openSourcePlaceEquiv c₁ j₁
local notation "v₂" => Inertia.openSourcePlaceEquiv c₂ j₂
local notation "m₁" => Inertia.openSourceBoundaryModulus c₁ j₁
local notation "m₂" => Inertia.openSourceBoundaryModulus c₂ j₂
local notation "Ab" => TopologicalAbelianization.mk

local notation "π₁" => genericFirstSourceArithmeticDegree k₁ F₁ (j₁ ≫ c₁) p₁
local notation "π₂" => genericFirstSourceArithmeticDegree k₂ F₂ (j₂ ≫ c₂) p₂

variable (hchar : ringChar k₁ = ringChar k₂)
  (eX : closedPoints X₁ ≃ closedPoints X₂)

local notation "α[" e "]" =>
  arithmeticAbelianEquivOfFirst (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)) (MonoidHom.ker
    (ContinuousMonoidHom.toMonoidHom π₂)) e

/-- The actual closed-point correspondence gives the correspondence of
the original function-field places through the proved original models. -/
def originalFirstPlaceEquiv :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    Place k₁ F₁ ≃ Place k₂ F₂ := by
  intro firstBaseAlgebra secondBaseAlgebra
  exact genericFirstPlaceEquiv c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX

omit [Finite k₁] [Finite k₂] [IsNormalIntegral U₁] [IsNormalIntegral U₂] in
/-- The place correspondence retains the specified original closed points. -/
theorem originalFirstPlaceEquiv_apply :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (x : closedPoints X₁),
    originalFirstPlaceEquiv c₁ j₁ c₂ j₂ eX (v₁ x) = v₂ (eX x) := by
  intro firstBaseAlgebra secondBaseAlgebra x
  exact genericFirstPlaceEquiv_apply c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX x

omit [Finite k₁] [Finite k₂] [IsNormalIntegral U₁] [IsNormalIntegral U₂] in
/-- The reduced boundary modulus is carried to the original reduced
boundary modulus, because the actual omitted points correspond. -/
theorem originalFirstPlaceEquiv_modulus :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ (_ : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (v : Place k₁ F₁),
    m₂ (originalFirstPlaceEquiv c₁ j₁ c₂ j₂ eX v) = m₁ v := by
  intro firstBaseAlgebra secondBaseAlgebra hboundary v
  exact genericFirstPlaceEquiv_modulus c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX hboundary v

omit [IsNormalIntegral U₁] [IsNormalIntegral U₂] in
/-- Recovered original inertia conjugacy classes in the first quotient
give the ordinary-unit image equality used to construct the actual ray
map. Both comparisons are proved on the chosen actual normalization primes. -/
theorem originalFirstRayInertiaImages :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (_ : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (x : closedPoints X₁),
    ((FunctionField.RayClass.placeArtinUnitImage (v₁ x) 0).map
      (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F₁ Ω₁ p₁)).toMonoidHom).map
        (α[e]).toMulEquiv.toMonoidHom =
    (FunctionField.RayClass.placeArtinUnitImage (v₂ (eX x)) 0).map
      (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F₂ Ω₂ p₂)).toMonoidHom := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e hI x
  exact genericFirstRayInertiaImages c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ eX e hI x

/-- The actual ray isomorphism derived from the given first-quotient
isomorphism and the recovered original inertia conjugacy classes. -/
def originalFirstRayEquiv :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (_ : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (_ : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom),
    (localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) ≃ₜ*
      (localAbsoluteAbelianProfinite F₂ ⧸ FunctionField.RayClass.artinRaySubgroup m₂) := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e
    hboundary hI
  exact genericFirstRayEquiv c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI

local notation "γ[" e "," hboundary "," hI "]" =>
  originalFirstRayEquiv c₁ j₁ c₂ j₂ hchar eX e hboundary hI
local notation "eV" => originalFirstPlaceEquiv c₁ j₁ c₂ j₂ eX

/-- The actual ray map is induced by the same first-quotient input on
the full original arithmetic abelianization. -/
theorem originalFirstRayEquiv_abelian :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (hboundary : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (hI : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (a : TopologicalAbelianization Π₁),
    γ[e, hboundary, hI] (originalBoundaryRayAbelianHom c₁ j₁ a) =
      originalBoundaryRayAbelianHom c₂ j₂ (α[e] a) := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e
    hboundary hI a
  exact genericFirstRayEquiv_abelian c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI a

/-- Recovered original decomposition conjugacy classes give equality of
the actual closed local ray images under the constructed ray map. -/
theorem originalFirstRayEquiv_localImage :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (hboundary : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (hI : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (_ : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (x : closedPoints X₁),
    ((FunctionField.RayClass.localRayAbsoluteArtin m₁ (v₁ x)).range.topologicalClosure).map
      (γ[e, hboundary, hI]).toMulEquiv.toMonoidHom =
        (FunctionField.RayClass.localRayAbsoluteArtin m₂ (v₂ (eX x))).range.topologicalClosure := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e
    hboundary hI hD x
  exact genericFirstRayEquiv_localImage c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI hD x

/-- The actual closed-local-image membership condition for
multiplicative reconstruction follows in both directions. -/
theorem originalFirstRayEquiv_localClosure :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (hboundary : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (hI : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (_ : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (v : Place k₁ F₁)
      (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁),
    g ∈ (FunctionField.RayClass.localRayAbsoluteArtin m₁ v).range.topologicalClosure ↔
      γ[e, hboundary, hI] g ∈ (FunctionField.RayClass.localRayAbsoluteArtin m₂ (eV
        v)).range.topologicalClosure := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e
    hboundary hI hD v g
  obtain ⟨x, rfl⟩ := (v₁).surjective v
  rw [originalFirstPlaceEquiv_apply]
  have himage := originalFirstRayEquiv_localImage c₁ j₁ c₂ j₂ hchar eX e hboundary hI hD x
  constructor
  · intro hg
    rw [← himage]
    exact ⟨g, hg, rfl⟩
  · intro hg
    rw [← himage] at hg
    obtain ⟨a, ha, hag⟩ := hg
    rw [(γ[e, hboundary, hI]).injective hag] at ha
    exact ha

section Arithmetic

/-- The original marking of the first quotient gives preservation of
the actual normalized arithmetic ray degree. -/
theorem originalFirstRayEquiv_degree :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (hboundary : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (hI : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (_ : ∀ g, arithmeticFirstProjection π₂ (e g) = arithmeticFirstProjection π₁ g)
      (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁),
    FunctionField.RayClass.rayAbelianDegree m₂ (γ[e, hboundary, hI] g) =
      FunctionField.RayClass.rayAbelianDegree m₁ g := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e
    hboundary hI he g
  exact genericFirstRayEquiv_degree c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI he g

section Multiplication

/-- The original rational-function units, with multiplication, recovered
from this same marked first quotient and its recovered original local
groups. Two actual boundary points supply the local reciprocity anchors. -/
def originalFirstReconstructedFunctionUnits :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (_ : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (_ : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (_ : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (_ : ∀ g, arithmeticFirstProjection π₂ (e g) = arithmeticFirstProjection π₁ g)
      (x₀ x₁ : closedPoints X₁) (_ : x₀ ≠ x₁)
    (_ : x₀.val ∉ Set.range j₁) (_ : x₁.val ∉ Set.range j₁),
    F₁ˣ ≃* F₂ˣ := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e
    hboundary hI hD he x₀ x₁ hneq hx₀ hx₁
  exact genericFirstReconstructedFunctionUnits c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI hD
    he
    x₀ x₁ hneq hx₀ hx₁

/-- The multiplicative map on the actual original function fields,
including zero, obtained from the same input first-quotient isomorphism. -/
def originalFirstReconstructedFunction :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (_ : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (_ : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (_ : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (_ : ∀ g, arithmeticFirstProjection π₂ (e g) = arithmeticFirstProjection π₁ g)
      (x₀ x₁ : closedPoints X₁) (_ : x₀ ≠ x₁)
    (_ : x₀.val ∉ Set.range j₁) (_ : x₁.val ∉ Set.range j₁),
    F₁ ≃* F₂ := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e
    hboundary hI hD he x₀ x₁ hneq hx₀ hx₁
  exact genericFirstReconstructedFunction c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI hD he x₀
    x₁
    hneq hx₀ hx₁

/-- The extension to zero keeps the same reconstructed original unit. -/
theorem originalFirstReconstructedFunction_apply_units :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (hboundary : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (hI : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (hD : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (he : ∀ g, arithmeticFirstProjection π₂ (e g) = arithmeticFirstProjection π₁ g)
      (x₀ x₁ : closedPoints X₁) (hneq : x₀ ≠ x₁)
    (hx₀ : x₀.val ∉ Set.range j₁) (hx₁ : x₁.val ∉ Set.range j₁)
      (f : F₁ˣ),
    originalFirstReconstructedFunction c₁ j₁ c₂ j₂ hchar eX e hboundary hI hD he
      x₀ x₁ hneq hx₀ hx₁ (f : F₁) =
    (originalFirstReconstructedFunctionUnits c₁ j₁ c₂ j₂ hchar eX e hboundary hI hD he
      x₀ x₁ hneq hx₀ hx₁ f : F₂) := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e
    hboundary hI hD he x₀ x₁ hneq hx₀ hx₁ f
  have h := genericFirstReconstructedFunction_apply_units c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂
    hchar eX e hboundary hI hD he x₀ x₁ hneq hx₀ hx₁ f
  have hmap :
      originalFirstReconstructedFunction c₁ j₁ c₂ j₂ hchar eX e hboundary hI hD he
        x₀ x₁ hneq hx₀ hx₁ =
      genericFirstReconstructedFunction c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI
        hD he x₀ x₁ hneq hx₀ hx₁ := rfl
  have hunits :
      originalFirstReconstructedFunctionUnits c₁ j₁ c₂ j₂ hchar eX e hboundary hI hD he
        x₀ x₁ hneq hx₀ hx₁ =
      genericFirstReconstructedFunctionUnits c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI
        hD he x₀ x₁ hneq hx₀ hx₁ := rfl
  rw [hmap, hunits]
  exact h

/-- Every original place retains its exact normalized integer order
under the reconstructed multiplication. -/
theorem originalFirstReconstructedFunction_order :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (hboundary : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (hI : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (hD : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (he : ∀ g, arithmeticFirstProjection π₂ (e g) = arithmeticFirstProjection π₁ g)
      (x₀ x₁ : closedPoints X₁) (hneq : x₀ ≠ x₁)
    (hx₀ : x₀.val ∉ Set.range j₁) (hx₁ : x₁.val ∉ Set.range j₁)
      (f : F₁) (v : Place k₁ F₁),
    (eV v).ord (originalFirstReconstructedFunction c₁ j₁ c₂ j₂ hchar eX e hboundary hI hD he
      x₀ x₁ hneq hx₀ hx₁ f) = v.ord f := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e
    hboundary hI hD he x₀ x₁ hneq hx₀ hx₁ f v
  have h := genericFirstReconstructedFunction_order c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂
    hchar eX e hboundary hI hD he x₀ x₁ hneq hx₀ hx₁ f v
  have hmap :
      originalFirstReconstructedFunction c₁ j₁ c₂ j₂ hchar eX e hboundary hI hD he
        x₀ x₁ hneq hx₀ hx₁ =
      genericFirstReconstructedFunction c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI
        hD he x₀ x₁ hneq hx₀ hx₁ := rfl
  rw [hmap]
  exact h

/-- At each actual omitted point, the full residue-value-one predicate
is retained by the same reconstructed multiplication. -/
theorem originalFirstReconstructedFunction_boundary :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) U₁.functionField]
    [IsScalarTower k₁ (RatFunc k₁) U₁.functionField]
    [FunctionField k₁ U₁.functionField] [HasPrincipalDivisors k₁ U₁.functionField]
    [Algebra (RatFunc k₂) U₂.functionField]
    [IsScalarTower k₂ (RatFunc k₂) U₂.functionField]
    [FunctionField k₂ U₂.functionField] [HasPrincipalDivisors k₂ U₂.functionField]
      (e : ArithmeticFirstQuotient (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticFirstQuotient (π₂).toMonoidHom.ker)
      (hboundary : ∀ x : closedPoints X₁,
      x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (hI : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceInertiaHom p₁ (v₁ x) Q₁.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceInertiaHom p₂ (v₂ (eX x)) Q₂.asIdeal).toMonoidHom.range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (hD : ∀ x : closedPoints X₁,
      ∃ (Q₁ : MaximalSpectrum (normalizationCommAlgCat (v₁ x).toValuationSubring Ω₁))
        (Q₂ : MaximalSpectrum (normalizationCommAlgCat (v₂ (eX x)).toValuationSubring Ω₂))
        (b : ArithmeticFirstQuotient (π₂).toMonoidHom.ker),
        (((placeFieldSourceDecompositionHom p₁ (v₁ x) Q₁.asIdeal).range.map
          (arithmeticFirstMk (π₁).toMonoidHom.ker).toMonoidHom).map e.toMulEquiv.toMonoidHom) =
        ((placeFieldSourceDecompositionHom p₂ (v₂ (eX x)) Q₂.asIdeal).range.map
          (arithmeticFirstMk (π₂).toMonoidHom.ker).toMonoidHom).map (MulAut.conj b).toMonoidHom)
      (he : ∀ g, arithmeticFirstProjection π₂ (e g) = arithmeticFirstProjection π₁ g)
      (x₀ x₁ : closedPoints X₁) (hneq : x₀ ≠ x₁)
    (hx₀ : x₀.val ∉ Set.range j₁) (hx₁ : x₁.val ∉ Set.range j₁)
      (f : F₁) (x : closedPoints X₁)
      (_ : x.val ∉ Set.range j₁),
    (v₂ (eX x)).HasValue
      (originalFirstReconstructedFunction c₁ j₁ c₂ j₂ hchar eX e hboundary hI hD he
        x₀ x₁ hneq hx₀ hx₁ f) 1 ↔ (v₁ x).HasValue f 1 := by
  intro firstBaseAlgebra secondBaseAlgebra ratFuncAlgebra₁ ratFuncTower₁ functionField₁
    principalDivisors₁ ratFuncAlgebra₂ ratFuncTower₂ functionField₂ principalDivisors₂ e
    hboundary hI hD he x₀ x₁ hneq hx₀ hx₁ f x hx
  have h := genericFirstReconstructedFunction_boundary c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂
    hchar eX e hboundary hI hD he x₀ x₁ hneq hx₀ hx₁ f x hx
  have hmap :
      originalFirstReconstructedFunction c₁ j₁ c₂ j₂ hchar eX e hboundary hI hD he
        x₀ x₁ hneq hx₀ hx₁ =
      genericFirstReconstructedFunction c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar eX e hboundary hI
        hD he x₀ x₁ hneq hx₀ hx₁ := rfl
  rw [hmap]
  exact h

end Multiplication

end Arithmetic

end TwoOriginalCurves

end AnabelianGeometry.FiniteField
