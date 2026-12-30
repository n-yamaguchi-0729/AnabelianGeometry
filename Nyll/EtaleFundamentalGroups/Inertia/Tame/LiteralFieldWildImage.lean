/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildQuotient
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceBoundaryPlaces
public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve

/-! # Wild inertia in the literal function field -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory AlgebraicCurve
open EtaleFundamentalGroups NeronModelInfra

namespace EtaleFundamentalGroups.Inertia

universe u

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

/-- The original generic point of a compactification supplies its literal
stalk coefficient algebra, also when reached through an open chart. -/
theorem genericFieldSourceStalkAlgebra_eq_of_eq_fromSpecStalk
    {C : Scheme.{u}} [IsIntegral C]
    (p : Spec C.functionField ⟶ C) [IsDominant p] [IsPreimmersion p]
    (h : p = C.fromSpecStalk (genericPoint C)) (x : C) :
    genericFieldSourceStalkAlgebra p x =
      (inferInstance : Algebra (C.presheaf.stalk x) C.functionField) := by
  subst p
  apply Algebra.algebra_ext
  intro a
  change (genericFieldSourceRingEquiv (C.fromSpecStalk (genericPoint C)))
    (algebraMap (C.presheaf.stalk x) C.functionField a) = _
  rw [genericFieldSourceRingEquiv_fromSpecStalk]
  rfl

/-- The source place on the original field matches the place in the
literal smooth proper model at the very same point. -/
theorem closedPointSourcePlace_eq_literal_model
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (x : closedPoints C) (p : Spec C.functionField ⟶ C)
    [IsDominant p] [IsPreimmersion p] (h : p = C.fromSpecStalk (genericPoint C)) :
    let : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
    ∀ (hc : p ≫ c = ξ k C.functionField),
    closedPointSourcePlace c p hc x = (CurveModel.ofSmoothProperCurve c).placeOfPoint x := by
  intro alg hc
  subst p
  have hs := closedPointSourcePlace_fromSpecStalk c x
  refine hs.trans ?_
  apply Place.ext
  apply ValuationSubring.toSubring_injective
  exact (closedPointPlace_range c x).symm.trans
    ((CurveModel.ofSmoothProperCurve c).range_stalk_eq x)

end EtaleFundamentalGroups.Inertia

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups.Inertia SchemeTheory

namespace EtaleFundamentalGroups.Tame

universe u

attribute [local instance] Inertia.normalizationCommAlgGaloisAction
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion

/-- In the compactification's own function field the original boundary wild
image uses the literal stalk algebra, even when the source lies in the open. -/
theorem normalizationWildImageAt_eq_iSup_literalField
    (k Ω : Type u) [Field k] [Field Ω] {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    [Algebra C.functionField Ω] [IsSepClosure C.functionField Ω] [IsSepClosed Ω]
    (p : Spec C.functionField ⟶ U) [IsDominant p] [IsPreimmersion p]
    (hp : p ≫ j = C.fromSpecStalk (genericPoint C))
    (x : C) (hx : IsClosed ({x} : Set C)) :
    let A := C.presheaf.stalk x
    let _ : IsDiscreteValuationRing A :=
      SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
    let _ : Algebra A Ω := ((algebraMap C.functionField Ω).comp
      (algebraMap A C.functionField)).toAlgebra
    let _ : IsScalarTower A C.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    normalizationWildImageAt k C.functionField Ω c j p x hx =
      ⨆ Q : MaximalSpectrum (normalizationCommAlgCat A Ω),
        let _ : Q.asIdeal.IsMaximal := Q.isMaximal
        (actualNormalizationWildSubgroup A C.functionField Ω Q.asIdeal).map
          ((fieldSourceAbsoluteGaloisHom C.functionField Ω p).toMonoidHom.comp
            (actualNormalizationInertiaInclusion A C.functionField Ω Q.asIdeal).hom') := by
  intro A hD alg tower
  have he := genericFieldSourceStalkAlgebra_eq_of_eq_fromSpecStalk (p ≫ j) hp x
  let W (u : Algebra A C.functionField)
      (_ : @IsFractionRing A _ C.functionField _ u) :
      Subgroup (π₁ᵉᵗ(ξ C.functionField Ω ≫ p)) := by
    let _ : Algebra A C.functionField := u
    let _ : Algebra A Ω := ((algebraMap C.functionField Ω).comp
      (algebraMap A C.functionField)).toAlgebra
    let _ : IsScalarTower A C.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
    exact ⨆ Q : MaximalSpectrum (normalizationCommAlgCat A Ω),
      let _ : Q.asIdeal.IsMaximal := Q.isMaximal
      (actualNormalizationWildSubgroup A C.functionField Ω Q.asIdeal).map
        ((fieldSourceAbsoluteGaloisHom C.functionField Ω p).toMonoidHom.comp
          (actualNormalizationInertiaInclusion A C.functionField Ω Q.asIdeal).hom')
  have hW (a b : Algebra A C.functionField) (h : a = b)
      (ha : @IsFractionRing A _ C.functionField _ a)
      (hb : @IsFractionRing A _ C.functionField _ b) : W a ha = W b hb := by
    subst b
    rfl
  exact hW _ _ he (genericFieldSourceStalk_isFractionRing (p ≫ j) x) inferInstance

end EtaleFundamentalGroups.Tame
