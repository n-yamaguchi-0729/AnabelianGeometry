module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaHom

/-!
# The actual inertia parameter under a pointed change of chart

Both generic points use the same coordinate field and the same ambient
closure. A fixed element of the actual normalization inertia acts by the
same ambient field automorphism on every original finite étale fiber.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction

private theorem pointedHom_apply_eq_conjAut
    {X Y : Scheme} {Ω : Type} [Field Ω]
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (h : x ≫ f = y) (g : Aut (fiber x)) :
    pointedFundamentalGroupHom f x y h g =
      (eqToIso (congrArg fiber h)).conjAut (fundamentalGroupHom f x g) := by
  subst y
  rfl

/-- The two original generic inertia maps carry the same element before
abelianization, whenever their pointed comparison uses the same chart
field and normalization prime. -/
theorem genericPlaceInertiaHom_pointed_sameField_apply
    {K F Ω : Type} [Field K] [Field F] [Algebra K F] [Field Ω]
    (X Y : Scheme) [IsIntegral X] [IsIntegral Y]
    [Algebra F X.functionField] [Algebra F Y.functionField]
    [Algebra X.functionField Ω] [Algebra Y.functionField Ω] [Algebra F Ω]
    [IsScalarTower F X.functionField Ω] [IsScalarTower F Y.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω]
    [IsSepClosure Y.functionField Ω] [IsSepClosure F Ω]
    (f : X ⟶ Y)
    (hpoint : X.genericExtensionMorphism Ω ≫ f = Y.genericExtensionMorphism Ω)
    (hsX : Function.Surjective (algebraMap F X.functionField))
    (hsY : Function.Surjective (algebraMap F Y.functionField))
    (p : Place K F) [Algebra p.toValuationSubring Ω]
    [IsScalarTower p.toValuationSubring F Ω]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω))
    (τ : (actualNormalizationInertiaGroup p.toValuationSubring F Ω Q).carrier) :
    pointedFundamentalGroupHom f (X.genericExtensionMorphism Ω)
        (Y.genericExtensionMorphism Ω) hpoint (genericPlaceInertiaHom X p Q hsX τ) =
      genericPlaceInertiaHom Y p Q hsY τ := by
  let jX := X.fromSpecStalk (genericPoint X)
  let jY := Y.fromSpecStalk (genericPoint Y)
  let x := ξ X.functionField Ω ≫ jX
  let y := ξ Y.functionField Ω ≫ jY
  let σ := actualNormalizationInertiaElement p.toValuationSubring F Ω Q τ
  let σX := AlgEquiv.extendScalarsHomOfSurjective (A := Ω) hsX σ
  let σY := AlgEquiv.extendScalarsHomOfSurjective (A := Ω) hsY σ
  let uX := suppliedGaloisEquivFundamentalGroup X.functionField Ω σX
  let uY := suppliedGaloisEquivFundamentalGroup Y.functionField Ω σY
  have hX := fundamentalGroupHom_point_of_point_action jX (ξ X.functionField Ω) uX
    σX.toRingHom (suppliedGaloisEquivFundamentalGroup_point X.functionField Ω σX)
  have hY := fundamentalGroupHom_point_of_point_action jY (ξ Y.functionField Ω) uY
    σY.toRingHom (suppliedGaloisEquivFundamentalGroup_point Y.functionField Ω σY)
  have hf := fundamentalGroupHom_point_of_point_action f x
    (fieldSourceAbsoluteGaloisHom X.functionField Ω jX σX) σX.toRingHom hX
  have hp : x ≫ f = y := hpoint
  change pointedFundamentalGroupHom f x y hp
      (fieldSourceAbsoluteGaloisHom X.functionField Ω jX σX) =
    fieldSourceAbsoluteGaloisHom Y.functionField Ω jY σY
  rw [pointedHom_apply_eq_conjAut f x y hp]
  apply Aut.ext
  ext W w
  apply (fiberObjEquivHom y W).injective
  apply Over.OverMorphism.ext
  exact (point_action_of_eqToIso hp _ σX.toRingHom hf W w).trans (hY W w).symm

end AnabelianGeometry.WeightFiltration
