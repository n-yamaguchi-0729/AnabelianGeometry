/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayReconstruction

/-!
# Native ray compatibility statements

The original function-conjugation and restricted-product Artin claims are
expressed over fixed fields and actual maps. Ambient Galois automorphisms act
through their restrictions to the specified finite Galois intermediate field.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- The original reconstructed-function conjugation claim over abstract stage fields. -/
public def genericRayFunctionConjugationStatement
    {k F₁ F₂ S₁ S₂ : Type} [Field k] [Finite k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁]
    [FunctionField k F₁] [HasPrincipalDivisors k F₁]
    [Algebra k F₂] [Algebra (RatFunc k) F₂] [IsScalarTower k (RatFunc k) F₂]
    [FunctionField k F₂] [HasPrincipalDivisors k F₂]
    (m₁ : FunctionField.RayClass.Modulus k F₁)
    (m₂ : FunctionField.RayClass.Modulus k F₂)
    (places : Place k F₁ ≃ Place k F₂)
    (ray : (localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup m₁) ≃*
      (localAbsoluteAbelianProfinite F₂ ⧸ artinRaySubgroup m₂))
    (hclosureLeft hclosureRight : ∀ w g,
      g ∈ (localRayAbsoluteArtin m₁ w).range.topologicalClosure ↔
        ray g ∈ (localRayAbsoluteArtin m₂ (places w)).range.topologicalClosure)
    (hdegree : ∀ g, rayAbelianDegree m₂ (ray g) = rayAbelianDegree m₁ g)
    (leftAction : S₁ → F₁ → F₁) (rightAction : S₂ → F₂ → F₂)
    (sameLabel : S₁ → S₂ → Prop) : Prop :=
  ∀ (hb₁ : ∀ w : Place k F₁, ∃ z : Place k F₁, z ≠ w ∧ m₁ z ≠ 0)
    (hb₂ : ∀ w : Place k F₂, ∃ z : Place k F₂, z ≠ w ∧ m₂ z ≠ 0)
    (hz₁ : m₁ ≠ 0) (hz₂ : m₂ ≠ 0)
    (σ₁ : S₁) (σ₂ : S₂) (_hlabel : sameLabel σ₁ σ₂) (x : F₁),
    reconstructedRayFunction m₁ m₂ places ray hclosureLeft hdegree
        hb₁ hb₂ hz₁ hz₂ (leftAction σ₁ x) =
      rightAction σ₂
        (reconstructedRayFunction m₁ m₂ places ray hclosureRight hdegree
          hb₁ hb₂ hz₁ hz₂ x)

/-- Restriction of the original ambient automorphism to its actual finite Galois stage. -/
public def finiteGaloisStageAction
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (L : FiniteGaloisIntermediateField K Ω) :
    Gal(Ω/K) → L.toIntermediateField → L.toIntermediateField :=
  fun σ x => (σ.restrictNormal L.toIntermediateField) x


/-- The reconstructed restricted-product Artin square over four fixed stage fields. -/
public def nativeRestrictedRayTransferStatement
    {k SourceLower SourceUpper TargetLower TargetUpper : Type} [Field k] [Finite k]
    [Field SourceLower] [Algebra k SourceLower] [Algebra (RatFunc k) SourceLower]
    [IsScalarTower k (RatFunc k) SourceLower]
    [FunctionField k SourceLower] [HasPrincipalDivisors k SourceLower]
    [Field SourceUpper] [Algebra k SourceUpper] [Algebra (RatFunc k) SourceUpper]
    [IsScalarTower k (RatFunc k) SourceUpper]
    [FunctionField k SourceUpper] [HasPrincipalDivisors k SourceUpper]
    [Field TargetLower] [Algebra k TargetLower] [Algebra (RatFunc k) TargetLower]
    [IsScalarTower k (RatFunc k) TargetLower]
    [FunctionField k TargetLower] [HasPrincipalDivisors k TargetLower]
    [Field TargetUpper] [Algebra k TargetUpper] [Algebra (RatFunc k) TargetUpper]
    [IsScalarTower k (RatFunc k) TargetUpper]
    [FunctionField k TargetUpper] [HasPrincipalDivisors k TargetUpper]
    (sourceLowerModulus : FunctionField.RayClass.Modulus k SourceLower)
    (sourceUpperModulus : FunctionField.RayClass.Modulus k SourceUpper)
    (targetLowerModulus : FunctionField.RayClass.Modulus k TargetLower)
    (targetUpperModulus : FunctionField.RayClass.Modulus k TargetUpper)
    (lowerPlaces : Place k SourceLower ≃ Place k TargetLower)
    (upperPlaces : Place k SourceUpper ≃ Place k TargetUpper)
    (lowerRay : (localAbsoluteAbelianProfinite SourceLower ⧸
        artinRaySubgroup sourceLowerModulus) ≃*
      (localAbsoluteAbelianProfinite TargetLower ⧸ artinRaySubgroup targetLowerModulus))
    (upperRay : (localAbsoluteAbelianProfinite SourceUpper ⧸
        artinRaySubgroup sourceUpperModulus) ≃*
      (localAbsoluteAbelianProfinite TargetUpper ⧸ artinRaySubgroup targetUpperModulus))
    (lowerClosure : ∀ w g,
      g ∈ (localRayAbsoluteArtin sourceLowerModulus w).range.topologicalClosure ↔
        lowerRay g ∈ (localRayAbsoluteArtin targetLowerModulus
          (lowerPlaces w)).range.topologicalClosure)
    (upperClosure : ∀ w g,
      g ∈ (localRayAbsoluteArtin sourceUpperModulus w).range.topologicalClosure ↔
        upperRay g ∈ (localRayAbsoluteArtin targetUpperModulus
          (upperPlaces w)).range.topologicalClosure)
    (lowerDegree : ∀ g, rayAbelianDegree targetLowerModulus (lowerRay g) =
      rayAbelianDegree sourceLowerModulus g)
    (upperDegree : ∀ g, rayAbelianDegree targetUpperModulus (upperRay g) =
      rayAbelianDegree sourceUpperModulus g)
    (sourceTransfer : RayRestrictedProduct sourceLowerModulus →*
      RayRestrictedProduct sourceUpperModulus)
    (targetTransfer : RayRestrictedProduct targetLowerModulus →*
      RayRestrictedProduct targetUpperModulus) : Prop :=
  ∀ (sourceLowerBoundary : ∀ w : Place k SourceLower,
      ∃ z : Place k SourceLower, z ≠ w ∧ sourceLowerModulus z ≠ 0)
    (targetLowerBoundary : ∀ w : Place k TargetLower,
      ∃ z : Place k TargetLower, z ≠ w ∧ targetLowerModulus z ≠ 0)
    (sourceUpperBoundary : ∀ w : Place k SourceUpper,
      ∃ z : Place k SourceUpper, z ≠ w ∧ sourceUpperModulus z ≠ 0)
    (targetUpperBoundary : ∀ w : Place k TargetUpper,
      ∃ z : Place k TargetUpper, z ≠ w ∧ targetUpperModulus z ≠ 0),
    (restrictedProductAbsoluteArtin targetUpperModulus).comp
        ((reconstructedRestrictedRayEquiv sourceUpperModulus targetUpperModulus
          upperPlaces upperRay upperClosure upperDegree
          sourceUpperBoundary targetUpperBoundary).toMonoidHom.comp sourceTransfer) =
      (restrictedProductAbsoluteArtin targetUpperModulus).comp
        (targetTransfer.comp
          (reconstructedRestrictedRayEquiv sourceLowerModulus targetLowerModulus
            lowerPlaces lowerRay lowerClosure lowerDegree
            sourceLowerBoundary targetLowerBoundary).toMonoidHom)

end AnabelianGeometry.FiniteField.ArithmeticSection
