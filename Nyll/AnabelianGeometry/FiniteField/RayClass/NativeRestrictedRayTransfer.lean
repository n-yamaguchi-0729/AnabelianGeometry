/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRayCompatibilityStatements
public import Nyll.AnabelianGeometry.FiniteField.RayClass.NativeRayTransferSquare

/-!
# Reconstructed restricted products retain a native Artin square

For four fixed fields, the reconstructed maps retain their Artin images.
The two transfer Artin identities and the native ray square therefore give
the restricted-product Artin square. Concrete applications supply these
identities from their actual transfer maps.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve FunctionField FunctionField.RayClass LocalClassFieldTheory

namespace AnabelianGeometry.FiniteField.ArithmeticSection

/-- The native square and the two transfer Artin identities imply the exact
Artin square of the reconstructed restricted-product maps. -/
theorem nativeRestrictedRayTransferStatement_of_nativeSquare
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
      RayRestrictedProduct targetUpperModulus)
    (sourceRayTransfer :
      (localAbsoluteAbelianProfinite SourceLower ⧸ artinRaySubgroup sourceLowerModulus) →
        (localAbsoluteAbelianProfinite SourceUpper ⧸ artinRaySubgroup sourceUpperModulus))
    (targetRayTransfer :
      (localAbsoluteAbelianProfinite TargetLower ⧸ artinRaySubgroup targetLowerModulus) →
        (localAbsoluteAbelianProfinite TargetUpper ⧸ artinRaySubgroup targetUpperModulus))
    (sourceArtin : ∀ a, restrictedProductAbsoluteArtin sourceUpperModulus
        (sourceTransfer a) =
      sourceRayTransfer (restrictedProductAbsoluteArtin sourceLowerModulus a))
    (targetArtin : ∀ a, restrictedProductAbsoluteArtin targetUpperModulus
        (targetTransfer a) =
      targetRayTransfer (restrictedProductAbsoluteArtin targetLowerModulus a))
    (nativeSquare :
      nativeRayTransferSquare sourceRayTransfer targetRayTransfer lowerRay upperRay) :
    nativeRestrictedRayTransferStatement
      sourceLowerModulus sourceUpperModulus targetLowerModulus targetUpperModulus
      lowerPlaces upperPlaces lowerRay upperRay lowerClosure upperClosure lowerDegree upperDegree
      sourceTransfer targetTransfer := by
  unfold nativeRestrictedRayTransferStatement
  intro sourceLowerBoundary targetLowerBoundary sourceUpperBoundary targetUpperBoundary
  apply MonoidHom.ext
  intro a
  change restrictedProductAbsoluteArtin targetUpperModulus
      (reconstructedRestrictedRayEquiv sourceUpperModulus targetUpperModulus
        upperPlaces upperRay upperClosure upperDegree sourceUpperBoundary targetUpperBoundary
        (sourceTransfer a)) =
    restrictedProductAbsoluteArtin targetUpperModulus
      (targetTransfer
        (reconstructedRestrictedRayEquiv sourceLowerModulus targetLowerModulus
          lowerPlaces lowerRay lowerClosure lowerDegree sourceLowerBoundary targetLowerBoundary a))
  have upperArtin := reconstructedRestrictedRayEquiv_artin
    sourceUpperModulus targetUpperModulus upperPlaces upperRay upperClosure upperDegree
    sourceUpperBoundary targetUpperBoundary (sourceTransfer a)
  have lowerArtin := reconstructedRestrictedRayEquiv_artin
    sourceLowerModulus targetLowerModulus lowerPlaces lowerRay lowerClosure lowerDegree
    sourceLowerBoundary targetLowerBoundary a
  exact upperArtin.trans ((congrArg upperRay (sourceArtin a)).trans
    ((nativeSquare (restrictedProductAbsoluteArtin sourceLowerModulus a)).trans
      ((congrArg targetRayTransfer lowerArtin.symm).trans
        (targetArtin
          (reconstructedRestrictedRayEquiv sourceLowerModulus targetLowerModulus
            lowerPlaces lowerRay lowerClosure lowerDegree
            sourceLowerBoundary targetLowerBoundary a)).symm)))

end AnabelianGeometry.FiniteField.ArithmeticSection
