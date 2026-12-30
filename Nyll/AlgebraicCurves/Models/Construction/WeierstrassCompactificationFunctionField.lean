/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
public import Nyll.AlgebraicCurves.Geometry.AlgEquivFunctionFieldIso
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassAffineSchemeBaseChange
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-! # Function fields of base-changed Weierstrass compactifications -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace WeierstrassCurve

/-- The geometric function field of a compactification of a Weierstrass
affine model is the function field of the coefficient-wise base-changed
equation, over the actual coefficient field. -/
def compactificationFunctionFieldBaseChangeEquiv
    {k K : Type u} [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k)
    {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) (j : W.affineScheme ⟶ C) [IsOpenImmersion j]
    (hj : j ≫ c = W.affineSchemeToBase) :
    let β := Spec.algebraMap k K
    let Y := pullback β c
    ∀ [AlgebraicGeometry.IsIntegral Y],
    let _ : Algebra K Y.functionField := (baseToFunctionField (pullback.fst β c)).toAlgebra
    Y.functionField ≃ₐ[K] (W.map (algebraMap k K)).toAffine.FunctionField := by
  intro β Y hY hAlg
  let X := pullback β W.affineSchemeToBase
  let cK : Y ⟶ Spec (.of K) := pullback.fst β c
  let J : X ⟶ Y := pullback.lift (pullback.fst β W.affineSchemeToBase)
    (pullback.snd β W.affineSchemeToBase ≫ j)
    (by exact pullback.condition.trans (by rw [Category.assoc, hj]))
  have hJ : J ≫ cK = pullback.fst β W.affineSchemeToBase := pullback.lift_fst _ _ _
  have hCart : IsPullback J (pullback.snd β W.affineSchemeToBase) (pullback.snd β c) j := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (.of_hasPullback β c)
    rw [hJ, hj]
    exact .of_hasPullback β W.affineSchemeToBase
  let : IsOpenImmersion J := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    hCart.flip ‹IsOpenImmersion j›
  let W' := W.map (algebraMap k K)
  let I : X ≅ W'.affineScheme := W.affineSchemeBaseChangeIso (K := K)
  let J' : W'.affineScheme ⟶ Y := I.inv ≫ J
  have hJ' : J' ≫ cK = W'.affineSchemeToBase := by
    rw [show J' = I.inv ≫ J from rfl, Category.assoc, hJ]
    exact W.affineSchemeBaseChangeIso_inv_base
  let : IsOpenImmersion J' := inferInstanceAs (IsOpenImmersion (I.inv ≫ J))
  let : Algebra K W'.affineScheme.functionField :=
    (baseToFunctionField W'.affineSchemeToBase).toAlgebra
  let e : Y.functionField ≃ₐ[K] W'.affineScheme.functionField :=
    AlgEquiv.ofCommutes J'.functionFieldRingEquivOfIsOpenImmersion
      (by
        intro a
        change J'.denseFieldMap J'.denseRange_of_isOpenImmersion (baseToFunctionField cK a) =
          baseToFunctionField W'.affineSchemeToBase a
        rw [Scheme.Hom.functionFieldMap_baseToFunctionField, hJ'])
  exact e.trans W'.affineSchemeFunctionFieldEquivOver.symm

/-- The original geometric genus of a Weierstrass compactification can be
computed in the coefficient-wise base-changed equation. -/
theorem geometricGenus_eq_genusFF_of_affineScheme_openImmersion
    {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    (W : WeierstrassCurve k) {C : Scheme.{u}} [AlgebraicGeometry.IsIntegral C]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : W.affineScheme ⟶ C) [IsOpenImmersion j] (hj : j ≫ c = W.affineSchemeToBase) :
    SmoothProperCurve.geometricGenus k c = genusFF K (W.map (algebraMap k K)).toAffine.FunctionField
    := by
  let β := Spec.algebraMap k K
  let X := pullback β c
  let Y := pullback c β
  let cX := pullback.fst β c
  let cY := pullback.snd c β
  let : AlgebraicGeometry.IsIntegral X := GeometricallyIntegral.geometrically_isIntegral (f := c) β
    (pullback.snd β c) cX (IsPullback.of_hasPullback β c).flip
  let : AlgebraicGeometry.IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral (f := c) β
    (pullback.fst c β) cY (IsPullback.of_hasPullback c β)
  let _ : Algebra K X.functionField := (baseToFunctionField cX).toAlgebra
  let _ : Algebra K Y.functionField := (baseToFunctionField cY).toAlgebra
  obtain ⟨e⟩ := nonempty_algEquiv_functionField_of_iso cX cY (pullbackSymmetry β c)
    (pullbackSymmetry_hom_comp_snd β c)
  exact (SmoothProperCurve.geometricGenus_eq_genusFF_baseChange k c K).trans
    ((genusFF_eq_of_algEquiv e).symm.trans
      (genusFF_eq_of_algEquiv (W.compactificationFunctionFieldBaseChangeEquiv (K := K) c j hj)))

end WeierstrassCurve
