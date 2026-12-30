/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.GenericPlaceInertiaChartImage
public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspConstantPullbackInertia

/-! # The original closed-cusp inertia in the chosen geometric chart -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory SchemeTheory EtaleFundamentalGroups.Inertia
open AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.CuspidalInertia

attribute [local instance] normalizationCommAlgGaloisAction normalizationInertiaImageAction

private theorem closedCusp_pointed_identity_comp
    {X Y : Scheme} [IsIntegral Y] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (f : Y ⟶ X) (x y : Spec (.of Ω) ⟶ Y) (z : Spec (.of Ω) ⟶ X)
    (hxy : x ≫ 𝟙 Y = y) (hyz : y ≫ f = z) (hxz : x ≫ f = z) :
    (pointedFundamentalGroupHom f y z hyz).toMonoidHom.comp
        (pointedFundamentalGroupHom (𝟙 Y) x y hxy).toMonoidHom =
      (pointedFundamentalGroupHom f x z hxz).toMonoidHom := by
  have h : x = y := (Category.comp_id x).symm.trans hxy
  cases h
  rw [pointedFundamentalGroupHom_id x]
  apply MonoidHom.ext
  intro g
  rfl

variable (k A B F κ L Ω : Type)
  [Field k] [CommRing A] [CommRing B] [Field F] [Field κ] [Field L] [Field Ω]
  [Algebra κ L] (w : Place κ L)

variable [Algebra k A] [Algebra k F] [Algebra k κ] [Algebra k Ω]
  [Algebra A B] [Algebra.IsIntegral A B] [Algebra B w.toValuationSubring]
  [Algebra A F] [IsFractionRing A F]
  [Algebra B L] [IsFractionRing B L]
  [Algebra F L] [Algebra F Ω] [Algebra κ Ω] [Algebra L Ω]
  [Algebra A Ω] [Algebra B Ω] [Algebra w.toValuationSubring Ω]
  [IsScalarTower A B Ω] [IsScalarTower B w.toValuationSubring Ω]
  [IsScalarTower A F Ω] [IsScalarTower k A Ω] [IsScalarTower k F Ω] [IsScalarTower k κ Ω]
  [IsScalarTower F L Ω] [IsScalarTower κ L Ω] [IsScalarTower B L Ω]
  [IsScalarTower w.toValuationSubring L Ω]
  [IsGalois F Ω] [IsGalois L Ω] [IsAlgClosed κ] [IsAlgClosure k κ]
  (P : Ideal B) [P.IsPrime] [IsLocalization.AtPrime w.toValuationSubring P]
  (Q : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal]
  [Algebra.IsAlgebraic k (A ⧸ Q.under A)]
  (hQover : (Q.comap (normalizationIntegralBaseRingEquiv A B Ω).toRingHom).LiesOver P)
  (hgen : IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤)

include k hQover hgen in
/-- In the actual geometric chart the chosen place inertia maps to the
original inertia of the same closed cusp, with the supplied geometric point. -/
theorem closedCusp_original_place_inertia_image
    {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    [Algebra L Y.functionField] [Algebra Y.functionField Ω]
    [IsScalarTower L Y.functionField Ω]
    [IsSepClosure F Ω] [IsSepClosure L Ω] [IsSepClosure Y.functionField Ω] [IsSepClosed Ω]
    (hsurj : Function.Surjective (algebraMap L Y.functionField)) (f : Y ⟶ X)
    (jgeom : Spec (.of L) ⟶ Y) (jarith : Spec (.of F) ⟶ X)
    (hchart : (ξ Y.functionField Ω ≫ Y.fromSpecStalk (genericPoint Y)) ≫ 𝟙 Y = ξ L Ω ≫ jgeom)
    (hpoint : (ξ L Ω ≫ jgeom) ≫ f = ξ F Ω ≫ jarith) :
    let QB := Q.comap (normalizationIntegralBaseRingEquiv A B Ω).toRingHom
    let q := QB.map (normalizationBaseLocalizationRingMap B w.toValuationSubring Ω)
    let xi := ξ Y.functionField Ω ≫ Y.fromSpecStalk (genericPoint Y)
    let xarith := ξ F Ω ≫ jarith
    let hactual : xi ≫ f = xarith :=
      (congrArg (fun t => t ≫ f) ((Category.comp_id xi).symm.trans hchart)).trans hpoint
    (genericPlaceInertia Y w q).map
        (pointedFundamentalGroupHom f xi xarith hactual).toMonoidHom =
      (Q.inertia Gal(Ω/F)).map (fieldSourceAbsoluteGaloisHom F Ω jarith).toMonoidHom := by
  intro QB q xi xarith hactual
  let xchart := ξ L Ω ≫ jgeom
  let a := (pointedFundamentalGroupHom f xchart xarith hpoint).toMonoidHom
  let d := (pointedFundamentalGroupHom (𝟙 Y) xi xchart hchart).toMonoidHom
  let i := (pointedFundamentalGroupHom f xi xarith hactual).toMonoidHom
  have hcomp : a.comp d = i :=
    closedCusp_pointed_identity_comp f xi xchart xarith hchart hpoint hactual
  have hi :
      (genericPlaceInertia Y w q).map d =
        (q.inertia Gal(Ω/L)).map (fieldSourceAbsoluteGaloisHom L Ω jgeom).toMonoidHom :=
    genericPlaceInertia_pointed_chart_image Y w q hsurj jgeom hchart
  change (genericPlaceInertia Y w q).map i = _
  rw [← hcomp, ← Subgroup.map_map, hi]
  exact closedCusp_integralLocalized_pointed_inertia_image
    k A B w.toValuationSubring F κ L Ω P Q hQover hgen f jgeom jarith hpoint

end AnabelianGeometry.CuspidalInertia
