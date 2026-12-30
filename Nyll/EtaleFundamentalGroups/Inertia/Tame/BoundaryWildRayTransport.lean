/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.GenericSourceRayTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayWildImageTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.ArithmeticConstantScaling
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinRamification
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization

/-!
# Transport of the actual ray quotient from original inertia images

An isomorphism of the original fundamental-group abelianizations which
preserves their original ordinary-inertia images also preserves their
original principal-unit images. The actual boundary correspondence then
preserves the actual abelian image of the boundary-wild kernel.

Quotienting these original abelianizations and using the proved native
boundary-wild/ray comparisons constructs the actual ray isomorphism. Its
square with the original fundamental-group ray maps is proved on the
same original representatives. The arithmetic degree follows from that
square and the original marked arithmetic character.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory LocalClassFieldTheory TopologicalSpace

namespace EtaleFundamentalGroups.Tame

attribute [local instance]
  Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

section OriginalAbelianMap

variable {k : Type u} [Field k] [Finite k]
  {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ X) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "p" => U.fromSpecStalk (genericPoint U)
local notation "hp₀" => fromSpecStalk_genericPoint_comp_base (j ≫ c)
local notation "Π" => π₁ᵉᵗ(ξ F Ω ≫ p)
local notation "m" => Inertia.openSourceBoundaryModulus c j
local notation "Ab" => ProCGroups.Abelian.TopologicalAbelianization.mk

/-- The actual original ray map factored through the original
fundamental-group abelianization. -/
def originalBoundaryRayAbelianHom :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    TopologicalAbelianization Π →ₜ*
      (localAbsoluteAbelianProfinite F ⧸ FunctionField.RayClass.artinRaySubgroup m) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact genericBoundaryRayAbelianHom c j p hp₀

/-- The abelian map retains each original fundamental-group representative. -/
theorem originalBoundaryRayAbelianHom_mk :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    ∀ (γ : Π),
    originalBoundaryRayAbelianHom c j (Ab Π γ) = originalBoundaryRayHom c j γ := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors γ
  exact genericBoundaryRayAbelianHom_mk c j p hp₀ γ

/-- Every actual ray class comes from an original fundamental-group
abelian class, by the original generic Galois map. -/
theorem originalBoundaryRayAbelianHom_surjective :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    Function.Surjective (originalBoundaryRayAbelianHom c j) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors
  exact genericBoundaryRayAbelianHom_surjective c j p hp₀

/-- Mapping an original subgroup through the actual ray map agrees with
first taking its original abelian image. -/
theorem originalBoundaryRayAbelianHom_subgroup :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    ∀ (H : Subgroup Π),
    (H.map (Ab Π)).map (originalBoundaryRayAbelianHom c j).toMonoidHom =
      H.map (originalBoundaryRayHom c j).toMonoidHom := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors H
  exact genericBoundaryRayAbelianHom_subgroup c j p hp₀ H

section Arithmetic

/-- The original arithmetic character on the same abelian ray
representative is scaled by the actual finite constant degree. This
formula also applies when the original base does not contain all constants. -/
theorem originalBoundaryRayAbelianHom_scaled_degree :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    let _ : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
    let _ : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (a : TopologicalAbelianization Π),
    ProCGroups.Abelian.TopologicalAbelianization.lift
        (originalArithmeticDegree k F Ω (j ≫ c) p) a =
      Multiplicative.ofAdd
        (Module.finrank k (algebraicClosure k F) •
          (FunctionField.RayClass.rayAbelianDegree m
            (originalBoundaryRayAbelianHom c j a)).toAdd) := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors closureAlgebra
      closureTower a
  exact genericBoundaryRayAbelianHom_scaled_degree c j p hp₀ a

variable [GeometricallyIntegral (j ≫ c)]

/-- The actual ray degree on every original abelian representative is
the lift of the original arithmetic Frobenius character. -/
theorem originalBoundaryRayAbelianHom_degree :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    let _ : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
    let _ : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (a : TopologicalAbelianization Π),
    FunctionField.RayClass.rayAbelianDegree m (originalBoundaryRayAbelianHom c j a) =
      ProCGroups.Abelian.TopologicalAbelianization.lift
        (originalArithmeticDegree k F Ω (j ≫ c) p) a := by
  intro baseAlgebra rationalAlgebra rationalTower functionField principalDivisors closureAlgebra
      closureTower a
  exact genericBoundaryRayAbelianHom_degree c j p hp₀ a

end Arithmetic

end OriginalAbelianMap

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
local notation "N₁" => boundaryWildKernel k₁ F₁ Ω₁ c₁ j₁ p₁
local notation "N₂" => boundaryWildKernel k₂ F₂ Ω₂ c₂ j₂ p₂
local notation "B₁" => BoundaryWildQuotient k₁ F₁ Ω₁ c₁ j₁ p₁
local notation "B₂" => BoundaryWildQuotient k₂ F₂ Ω₂ c₂ j₂ p₂
local notation "m₁" => Inertia.openSourceBoundaryModulus c₁ j₁
local notation "m₂" => Inertia.openSourceBoundaryModulus c₂ j₂
local notation "a₁" => ProCGroups.Abelian.TopologicalAbelianization.map
  (fieldSourceAbsoluteGaloisHom F₁ Ω₁ p₁)
local notation "a₂" => ProCGroups.Abelian.TopologicalAbelianization.map
  (fieldSourceAbsoluteGaloisHom F₂ Ω₂ p₂)
local notation "Ab" => ProCGroups.Abelian.TopologicalAbelianization.mk

omit [IsNormalIntegral U₁] in
/-- Ordinary-inertia image preservation forces actual principal-unit
image preservation in the original fundamental-group abelianization. -/
theorem originalPrincipalUnitImage_transport :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) F₁] [IsScalarTower k₁ (RatFunc k₁) F₁]
      [FunctionField k₁ F₁] [HasPrincipalDivisors k₁ F₁]
      [Algebra (RatFunc k₂) F₂] [IsScalarTower k₂ (RatFunc k₂) F₂]
      [FunctionField k₂ F₂] [HasPrincipalDivisors k₂ F₂],
    ∀ (_ : ringChar k₁ = ringChar k₂)
      (α : TopologicalAbelianization Π₁ ≃ₜ* TopologicalAbelianization Π₂)
      (eX : closedPoints X₁ ≃ closedPoints X₂)
      (_ : ∀ x : closedPoints X₁,
        ((FunctionField.RayClass.placeArtinUnitImage (Inertia.openSourcePlaceEquiv c₁ j₁ x) 0).map
          (a₁).toMonoidHom).map α.toMulEquiv.toMonoidHom =
            (FunctionField.RayClass.placeArtinUnitImage
              (Inertia.openSourcePlaceEquiv c₂ j₂ (eX x)) 0).map (a₂).toMonoidHom),
    ∀ (x : closedPoints X₁),
    ((FunctionField.RayClass.placeArtinUnitImage (Inertia.openSourcePlaceEquiv c₁ j₁ x) 1).map
      (a₁).toMonoidHom).map α.toMulEquiv.toMonoidHom =
        (FunctionField.RayClass.placeArtinUnitImage
          (Inertia.openSourcePlaceEquiv c₂ j₂ (eX x)) 1).map (a₂).toMonoidHom := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
      rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ hchar α eX hinertia x
  exact genericPrincipalUnitImage_transport c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂ hchar α eX hinertia x

omit [IsNormalIntegral U₁] in
/-- The actual abelian images of the original closed boundary-wild
kernels correspond. This is derived from ordinary inertia and the actual
boundary correspondence, without a wild-image preservation premise. -/
theorem boundaryWildKernel_abelian_image_transport :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) F₁] [IsScalarTower k₁ (RatFunc k₁) F₁]
      [FunctionField k₁ F₁] [HasPrincipalDivisors k₁ F₁]
      [Algebra (RatFunc k₂) F₂] [IsScalarTower k₂ (RatFunc k₂) F₂]
      [FunctionField k₂ F₂] [HasPrincipalDivisors k₂ F₂],
    ∀ (_ : ringChar k₁ = ringChar k₂)
      (α : TopologicalAbelianization Π₁ ≃ₜ* TopologicalAbelianization Π₂)
      (eX : closedPoints X₁ ≃ closedPoints X₂)
      (_ : ∀ x : closedPoints X₁,
        x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (_ : ∀ x : closedPoints X₁,
        ((FunctionField.RayClass.placeArtinUnitImage (Inertia.openSourcePlaceEquiv c₁ j₁ x) 0).map
          (a₁).toMonoidHom).map α.toMulEquiv.toMonoidHom =
            (FunctionField.RayClass.placeArtinUnitImage
              (Inertia.openSourcePlaceEquiv c₂ j₂ (eX x)) 0).map (a₂).toMonoidHom),
    ((N₁).map (Ab Π₁)).map α.toMulEquiv.toMonoidHom = (N₂).map (Ab Π₂) := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
      rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ hchar α eX hboundary
      hinertia
  exact genericBoundaryWildKernel_abelian_image_transport c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂
    hchar α eX hboundary hinertia

/-- The actual abelianized boundary-wild quotients reconstructed from
original abelian inertia images. -/
def boundaryWildAbelianEquivOfInertia :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) F₁] [IsScalarTower k₁ (RatFunc k₁) F₁]
      [FunctionField k₁ F₁] [HasPrincipalDivisors k₁ F₁]
      [Algebra (RatFunc k₂) F₂] [IsScalarTower k₂ (RatFunc k₂) F₂]
      [FunctionField k₂ F₂] [HasPrincipalDivisors k₂ F₂],
    ∀ (_ : ringChar k₁ = ringChar k₂)
      (α : TopologicalAbelianization Π₁ ≃ₜ* TopologicalAbelianization Π₂)
      (eX : closedPoints X₁ ≃ closedPoints X₂)
      (_ : ∀ x : closedPoints X₁,
        x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (_ : ∀ x : closedPoints X₁,
        ((FunctionField.RayClass.placeArtinUnitImage (Inertia.openSourcePlaceEquiv c₁ j₁ x) 0).map
          (a₁).toMonoidHom).map α.toMulEquiv.toMonoidHom =
            (FunctionField.RayClass.placeArtinUnitImage
              (Inertia.openSourcePlaceEquiv c₂ j₂ (eX x)) 0).map (a₂).toMonoidHom),
    TopologicalAbelianization B₁ ≃ₜ* TopologicalAbelianization B₂ := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
      rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ hchar α eX hboundary
      hinertia
  exact genericBoundaryWildAbelianEquivOfInertia c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂
    hchar α eX hboundary hinertia

/-- The actual reduced ray isomorphism constructed from the original
fundamental-group abelianization and its recovered ordinary inertia. -/
def originalRayEquivOfInertia :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) F₁] [IsScalarTower k₁ (RatFunc k₁) F₁]
      [FunctionField k₁ F₁] [HasPrincipalDivisors k₁ F₁]
      [Algebra (RatFunc k₂) F₂] [IsScalarTower k₂ (RatFunc k₂) F₂]
      [FunctionField k₂ F₂] [HasPrincipalDivisors k₂ F₂],
    ∀ (_ : ringChar k₁ = ringChar k₂)
      (α : TopologicalAbelianization Π₁ ≃ₜ* TopologicalAbelianization Π₂)
      (eX : closedPoints X₁ ≃ closedPoints X₂)
      (_ : ∀ x : closedPoints X₁,
        x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (_ : ∀ x : closedPoints X₁,
        ((FunctionField.RayClass.placeArtinUnitImage (Inertia.openSourcePlaceEquiv c₁ j₁ x) 0).map
          (a₁).toMonoidHom).map α.toMulEquiv.toMonoidHom =
            (FunctionField.RayClass.placeArtinUnitImage
              (Inertia.openSourcePlaceEquiv c₂ j₂ (eX x)) 0).map (a₂).toMonoidHom),
    (localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁) ≃ₜ*
      (localAbsoluteAbelianProfinite F₂ ⧸ FunctionField.RayClass.artinRaySubgroup m₂) := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
      rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ hchar α eX hboundary
      hinertia
  exact genericRayEquivOfInertia c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂
    hchar α eX hboundary hinertia

/-- The reconstructed ray isomorphism commutes with the actual original
abelian ray maps on every original abelian representative. -/
theorem originalRayEquivOfInertia_abelian :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) F₁] [IsScalarTower k₁ (RatFunc k₁) F₁]
      [FunctionField k₁ F₁] [HasPrincipalDivisors k₁ F₁]
      [Algebra (RatFunc k₂) F₂] [IsScalarTower k₂ (RatFunc k₂) F₂]
      [FunctionField k₂ F₂] [HasPrincipalDivisors k₂ F₂],
    ∀ (hchar : ringChar k₁ = ringChar k₂)
      (α : TopologicalAbelianization Π₁ ≃ₜ* TopologicalAbelianization Π₂)
      (eX : closedPoints X₁ ≃ closedPoints X₂)
      (hboundary : ∀ x : closedPoints X₁,
        x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (hinertia : ∀ x : closedPoints X₁,
        ((FunctionField.RayClass.placeArtinUnitImage (Inertia.openSourcePlaceEquiv c₁ j₁ x) 0).map
          (a₁).toMonoidHom).map α.toMulEquiv.toMonoidHom =
            (FunctionField.RayClass.placeArtinUnitImage
              (Inertia.openSourcePlaceEquiv c₂ j₂ (eX x)) 0).map (a₂).toMonoidHom),
    ∀ (a : TopologicalAbelianization Π₁),
    originalRayEquivOfInertia c₁ j₁ c₂ j₂ hchar α eX hboundary hinertia
      (originalBoundaryRayAbelianHom c₁ j₁ a) =
        originalBoundaryRayAbelianHom c₂ j₂ (α a) := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
      rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ hchar α eX hboundary
      hinertia a
  exact genericRayEquivOfInertia_abelian c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂
    hchar α eX hboundary hinertia a

/-- Corresponding original abelian subgroup images have corresponding
actual ray images under the constructed ray map. -/
theorem originalRayEquivOfInertia_subgroup :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) F₁] [IsScalarTower k₁ (RatFunc k₁) F₁]
      [FunctionField k₁ F₁] [HasPrincipalDivisors k₁ F₁]
      [Algebra (RatFunc k₂) F₂] [IsScalarTower k₂ (RatFunc k₂) F₂]
      [FunctionField k₂ F₂] [HasPrincipalDivisors k₂ F₂],
    ∀ (hchar : ringChar k₁ = ringChar k₂)
      (α : TopologicalAbelianization Π₁ ≃ₜ* TopologicalAbelianization Π₂)
      (eX : closedPoints X₁ ≃ closedPoints X₂)
      (hboundary : ∀ x : closedPoints X₁,
        x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (hinertia : ∀ x : closedPoints X₁,
        ((FunctionField.RayClass.placeArtinUnitImage (Inertia.openSourcePlaceEquiv c₁ j₁ x) 0).map
          (a₁).toMonoidHom).map α.toMulEquiv.toMonoidHom =
            (FunctionField.RayClass.placeArtinUnitImage
              (Inertia.openSourcePlaceEquiv c₂ j₂ (eX x)) 0).map (a₂).toMonoidHom),
    ∀ (H : Subgroup Π₁) (J : Subgroup Π₂)
    (_ : (H.map (Ab Π₁)).map α.toMulEquiv.toMonoidHom = J.map (Ab Π₂)),
    (H.map (originalBoundaryRayHom c₁ j₁).toMonoidHom).map
      (originalRayEquivOfInertia c₁ j₁ c₂ j₂ hchar α eX hboundary hinertia).toMulEquiv.toMonoidHom =
        J.map (originalBoundaryRayHom c₂ j₂).toMonoidHom := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
      rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ hchar α eX hboundary
      hinertia H J hHJ
  exact genericRayEquivOfInertia_subgroup c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂
    hchar α eX hboundary hinertia H J hHJ

section Arithmetic

/-- Preservation of the original arithmetic abelian character implies
preservation of the actual ray degree for the constructed ray map.
The constant degrees agree because their arithmetic images agree; neither
geometric integrality over the original base nor degree equality is assumed. -/
theorem originalRayEquivOfInertia_degree :
    let _ : Algebra k₁ F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k₂ F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k₁) F₁] [IsScalarTower k₁ (RatFunc k₁) F₁]
      [FunctionField k₁ F₁] [HasPrincipalDivisors k₁ F₁]
      [Algebra (RatFunc k₂) F₂] [IsScalarTower k₂ (RatFunc k₂) F₂]
      [FunctionField k₂ F₂] [HasPrincipalDivisors k₂ F₂],
    let _ : Algebra k₁ Ω₁ := ((algebraMap F₁ Ω₁).comp (algebraMap k₁ F₁)).toAlgebra
    let _ : IsScalarTower k₁ F₁ Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let _ : Algebra k₂ Ω₂ := ((algebraMap F₂ Ω₂).comp (algebraMap k₂ F₂)).toAlgebra
    let _ : IsScalarTower k₂ F₂ Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (hchar : ringChar k₁ = ringChar k₂)
      (α : TopologicalAbelianization Π₁ ≃ₜ* TopologicalAbelianization Π₂)
      (eX : closedPoints X₁ ≃ closedPoints X₂)
      (hboundary : ∀ x : closedPoints X₁,
        x.val ∉ Set.range j₁ ↔ (eX x).val ∉ Set.range j₂)
      (hinertia : ∀ x : closedPoints X₁,
        ((FunctionField.RayClass.placeArtinUnitImage (Inertia.openSourcePlaceEquiv c₁ j₁ x) 0).map
          (a₁).toMonoidHom).map α.toMulEquiv.toMonoidHom =
            (FunctionField.RayClass.placeArtinUnitImage
              (Inertia.openSourcePlaceEquiv c₂ j₂ (eX x)) 0).map (a₂).toMonoidHom),
    ∀ (_ : ∀ a : TopologicalAbelianization Π₁,
      ProCGroups.Abelian.TopologicalAbelianization.lift
        (originalArithmeticDegree k₂ F₂ Ω₂ (j₂ ≫ c₂) p₂) (α a) =
      ProCGroups.Abelian.TopologicalAbelianization.lift
        (originalArithmeticDegree k₁ F₁ Ω₁ (j₁ ≫ c₁) p₁) a)
    (g : localAbsoluteAbelianProfinite F₁ ⧸ FunctionField.RayClass.artinRaySubgroup m₁),
    FunctionField.RayClass.rayAbelianDegree m₂
      (originalRayEquivOfInertia c₁ j₁ c₂ j₂ hchar α eX hboundary hinertia g) =
        FunctionField.RayClass.rayAbelianDegree m₁ g := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra₁ rationalTower₁ functionField₁ principalDivisors₁
      rationalAlgebra₂ rationalTower₂ functionField₂ principalDivisors₂ closureAlgebra₁
      closureTower₁ closureAlgebra₂ closureTower₂ hchar α eX hboundary hinertia hdegree g
  exact genericRayEquivOfInertia_degree c₁ j₁ p₁ hp₁ c₂ j₂ p₂ hp₂
    hchar α eX hboundary hinertia hdegree g

end Arithmetic

end TwoOriginalCurves

end EtaleFundamentalGroups.Tame
