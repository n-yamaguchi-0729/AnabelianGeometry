/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageComparison
public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRayCompatibilityStatements
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.FieldIsomorphismReconstruction

/-!
# Function conjugation with fixed native stage presentations

The original reconstructed function uses the same stored field dictionaries
as its ray and place comparison. Actual field automorphisms and their closure
lifts supply its conjugation law through the existing field-isomorphism theorem.
-/

@[expose] public section

open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- Field-isomorphism covariance specialized to two fixed fields and their actual actions. -/
theorem genericRayFunctionConjugation_of_nativeSquare
    {k F₁ F₂ S₁ S₂ : Type} [baseField : Field k] [baseFinite : Finite k]
    [firstField : Field F₁] [secondField : Field F₂]
    [firstBase : Algebra k F₁] [firstRatFunc : Algebra (RatFunc k) F₁]
    [firstTower : IsScalarTower k (RatFunc k) F₁]
    [firstFunctionField : FunctionField k F₁] [firstDivisors : HasPrincipalDivisors k F₁]
    [secondBase : Algebra k F₂] [secondRatFunc : Algebra (RatFunc k) F₂]
    [secondTower : IsScalarTower k (RatFunc k) F₂]
    [secondFunctionField : FunctionField k F₂] [secondDivisors : HasPrincipalDivisors k F₂]
    (m₁ : FunctionField.RayClass.Modulus k F₁)
    (m₂ : FunctionField.RayClass.Modulus k F₂)
    (places : Place k F₁ ≃ Place k F₂)
    (ray : (localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup m₁) ≃*
      (localAbsoluteAbelianProfinite F₂ ⧸ artinRaySubgroup m₂))
    (closure : ∀ w g,
      g ∈ (localRayAbsoluteArtin m₁ w).range.topologicalClosure ↔
        ray g ∈ (localRayAbsoluteArtin m₂ (places w)).range.topologicalClosure)
    (degree : ∀ g, rayAbelianDegree m₂ (ray g) = rayAbelianDegree m₁ g)
    (leftAction : S₁ → F₁ ≃ₐ[k] F₁) (rightAction : S₂ → F₂ ≃ₐ[k] F₂)
    (leftClosure : S₁ → SeparableClosure F₁ ≃+* SeparableClosure F₁)
    (rightClosure : S₂ → SeparableClosure F₂ ≃+* SeparableClosure F₂)
    (leftLift : ∀ (σ : S₁) (x : F₁),
      leftClosure σ (algebraMap F₁ (SeparableClosure F₁) x) =
        algebraMap F₁ (SeparableClosure F₁) (leftAction σ x))
    (rightLift : ∀ (σ : S₂) (x : F₂),
      rightClosure σ (algebraMap F₂ (SeparableClosure F₂) x) =
        algebraMap F₂ (SeparableClosure F₂) (rightAction σ x))
    (sourceReduced : ∀ w : Place k F₁, m₁ w ≤ 1)
    (targetReduced : ∀ w : Place k F₂, m₂ w ≤ 1)
    (sourceInvariant : ∀ σ : S₁, fieldIsoRayModulus (leftAction σ) m₁ = m₁)
    (targetInvariant : ∀ σ : S₂, fieldIsoRayModulus (rightAction σ) m₂ = m₂)
    (sameLabel : S₁ → S₂ → Prop)
    (placeSquare : ∀ (σ₁ : S₁) (σ₂ : S₂), sameLabel σ₁ σ₂ →
      ∀ w : Place k F₁,
        fieldIsoPlaceRestrict (rightAction σ₂) (places w) =
          places (fieldIsoPlaceRestrict (leftAction σ₁) w))
    (nativeSquare : ∀ (σ₁ : S₁) (σ₂ : S₂), sameLabel σ₁ σ₂ →
      ∀ g : localAbsoluteAbelianProfinite F₁ ⧸ artinRaySubgroup m₁,
        ray (fieldIsoNativeRayHom (leftAction σ₁) m₁ m₁ sourceReduced
          (sourceInvariant σ₁) (leftClosure σ₁) (leftLift σ₁) g) =
        fieldIsoNativeRayHom (rightAction σ₂) m₂ m₂ targetReduced
          (targetInvariant σ₂) (rightClosure σ₂) (rightLift σ₂) (ray g)) :
    genericRayFunctionConjugationStatement m₁ m₂ places ray closure closure degree
      (fun σ x => leftAction σ x) (fun σ x => rightAction σ x) sameLabel := by
  unfold genericRayFunctionConjugationStatement
  intro sourceBoundary targetBoundary sourceNonzero targetNonzero σ₁ σ₂ hlabel x
  have supplied := @reconstructedRayFunction_fieldIso
    k F₁ F₁ k F₂ F₂
    baseField baseFinite firstField firstField firstBase firstBase
    firstRatFunc firstTower firstFunctionField firstDivisors
    firstRatFunc firstTower firstFunctionField firstDivisors
    baseField baseFinite secondField secondField secondBase secondBase
    secondRatFunc secondTower secondFunctionField secondDivisors
    secondRatFunc secondTower secondFunctionField secondDivisors
    (leftAction σ₁) (rightAction σ₂) (leftClosure σ₁) (rightClosure σ₂)
    (leftLift σ₁) (rightLift σ₂) m₁ m₂ m₁ m₂
    sourceReduced targetReduced (sourceInvariant σ₁) (targetInvariant σ₂)
    places places ray ray closure degree closure degree
    sourceBoundary targetBoundary sourceBoundary targetBoundary
    (placeSquare σ₁ σ₂ hlabel) (nativeSquare σ₁ σ₂ hlabel)
    sourceNonzero targetNonzero sourceNonzero targetNonzero x
  exact supplied

end AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

attribute [local instance] Data.field Data.baseAlgebra

variable {k S₁ S₂ : Type} [Field k] [Finite k]
  (source target : Data.{0, 0} k)
  (places : Places source ≃ Places target)
  (ray : RayGroup source ≃* RayGroup target)
  (closure : LocalClosure source target ray places)
  (degree : Degree source target ray)

/-- The original function-conjugation assertion with both native presentations fixed. -/
def FunctionConjugationStatement
    (leftAction : S₁ → source.carrier → source.carrier)
    (rightAction : S₂ → target.carrier → target.carrier)
    (sameLabel : S₁ → S₂ → Prop) : Prop :=
  @genericRayFunctionConjugationStatement k source.carrier target.carrier S₁ S₂ _ _
    source.field target.field
    source.baseAlgebra source.presentation.ratFuncAlgebra
    source.presentation.ratFuncTower source.presentation.functionField
    source.presentation.principalDivisors
    target.baseAlgebra target.presentation.ratFuncAlgebra
    target.presentation.ratFuncTower target.presentation.functionField
    target.presentation.principalDivisors
    source.modulus target.modulus places ray closure closure degree
    leftAction rightAction sameLabel

/-- The actual place and native ray squares imply conjugation of the same reconstructed function. -/
theorem functionConjugation_of_nativeSquare
    (leftAction : S₁ → source.carrier ≃ₐ[k] source.carrier)
    (rightAction : S₂ → target.carrier ≃ₐ[k] target.carrier)
    (leftClosure : S₁ → SeparableClosure source.carrier ≃+* SeparableClosure source.carrier)
    (rightClosure : S₂ → SeparableClosure target.carrier ≃+* SeparableClosure target.carrier)
    (leftLift : ∀ (σ : S₁) (x : source.carrier),
      leftClosure σ (algebraMap source.carrier (SeparableClosure source.carrier) x) =
        algebraMap source.carrier (SeparableClosure source.carrier) (leftAction σ x))
    (rightLift : ∀ (σ : S₂) (x : target.carrier),
      rightClosure σ (algebraMap target.carrier (SeparableClosure target.carrier) x) =
        algebraMap target.carrier (SeparableClosure target.carrier) (rightAction σ x))
    (sourceReduced : ∀ w : Places source, source.modulus w ≤ 1)
    (targetReduced : ∀ w : Places target, target.modulus w ≤ 1)
    (sourceInvariant : ∀ σ : S₁,
      fieldIsoRayModulus (leftAction σ) source.modulus = source.modulus)
    (targetInvariant : ∀ σ : S₂,
      fieldIsoRayModulus (rightAction σ) target.modulus = target.modulus)
    (sameLabel : S₁ → S₂ → Prop) :
    let : Algebra (RatFunc k) source.carrier := source.presentation.ratFuncAlgebra
    let : IsScalarTower k (RatFunc k) source.carrier := source.presentation.ratFuncTower
    let : FunctionField k source.carrier := source.presentation.functionField
    let : HasPrincipalDivisors k source.carrier := source.presentation.principalDivisors
    let : Algebra (RatFunc k) target.carrier := target.presentation.ratFuncAlgebra
    let : IsScalarTower k (RatFunc k) target.carrier := target.presentation.ratFuncTower
    let : FunctionField k target.carrier := target.presentation.functionField
    let : HasPrincipalDivisors k target.carrier := target.presentation.principalDivisors
    ∀ (_placeSquare : ∀ (σ₁ : S₁) (σ₂ : S₂), sameLabel σ₁ σ₂ →
        ∀ w : Places source,
          fieldIsoPlaceRestrict (rightAction σ₂) (places w) =
            places (fieldIsoPlaceRestrict (leftAction σ₁) w))
      (_nativeSquare : ∀ (σ₁ : S₁) (σ₂ : S₂), sameLabel σ₁ σ₂ →
        ∀ g : RayGroup source,
          ray (fieldIsoNativeRayHom (leftAction σ₁) source.modulus source.modulus
            sourceReduced (sourceInvariant σ₁) (leftClosure σ₁) (leftLift σ₁) g) =
          fieldIsoNativeRayHom (rightAction σ₂) target.modulus target.modulus
            targetReduced (targetInvariant σ₂) (rightClosure σ₂) (rightLift σ₂) (ray g)),
    FunctionConjugationStatement source target places ray closure degree
      (fun σ x => leftAction σ x) (fun σ x => rightAction σ x) sameLabel := by
  exact fun placeSquare nativeSquare => by
    have supplier := @genericRayFunctionConjugation_of_nativeSquare
      k source.carrier target.carrier S₁ S₂
      ‹Field k› ‹Finite k› source.field target.field
      source.baseAlgebra source.presentation.ratFuncAlgebra
      source.presentation.ratFuncTower source.presentation.functionField
      source.presentation.principalDivisors
      target.baseAlgebra target.presentation.ratFuncAlgebra
      target.presentation.ratFuncTower target.presentation.functionField
      target.presentation.principalDivisors
      source.modulus target.modulus places
    exact supplier ray closure degree
      leftAction rightAction leftClosure rightClosure leftLift rightLift
      sourceReduced targetReduced sourceInvariant targetInvariant
      sameLabel placeSquare nativeSquare

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
