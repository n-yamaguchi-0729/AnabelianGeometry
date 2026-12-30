/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.ModelIsoPlaceComparison
public import Nyll.AnabelianGeometry.WeightFiltration.SchemeIsoBoundaryInertia
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceSchemeConjugation
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SemilinearNormalizationInertia

/-!
# Geometric inertia follows the actual automorphism of the model

The pullback on function fields gives a lift to the ambient field of the
generic point and thus one geometric fiber path. The action of this path
carries each boundary inertia to its actual target place. The image in a
commutative quotient is independent of the target normalization prime.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia KummerTheory
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] normalizationCommAlgGaloisAction

private def valuationRingEquivOfPlaceEq
    {K F : Type} [Field K] [Field F] [Algebra K F] (e : F ≃ₐ[K] F)
    (v w : Place K F) (h : Place.congrRingEquiv e.toRingEquiv e.commutes w = v) :
    w.toValuationSubring ≃+* v.toValuationSubring :=
  h ▸ Place.congrValuationSubringEquiv e.toRingEquiv e.commutes w

private theorem valuationRingEquivOfPlaceEq_apply
    {K F : Type} [Field K] [Field F] [Algebra K F] (e : F ≃ₐ[K] F)
    (v w : Place K F) (h : Place.congrRingEquiv e.toRingEquiv e.commutes w = v)
    (x : w.toValuationSubring) :
    (valuationRingEquivOfPlaceEq e v w h x : F) = e x := by
  subst v
  rfl

private theorem genericPlaceInertia_eq_chart_image
    {K F Ω : Type} [Field K] [Field F] [Algebra K F] [Field Ω]
    (U : Scheme) [IsIntegral U] [Algebra F U.functionField]
    [Algebra U.functionField Ω] [Algebra F Ω] [IsScalarTower F U.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure U.functionField Ω] [IsSepClosure F Ω]
    (p : Place K F) [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    (Q : Ideal (normalizationCommAlgCat p.toValuationSubring Ω))
    (h : Function.Surjective (algebraMap F U.functionField)) :
    let μ := fieldSourceAbsoluteGaloisHom U.functionField Ω (U.fromSpecStalk (genericPoint U))
    let E := AlgEquiv.extendScalarsHomOfSurjective (A := Ω) h
    genericPlaceInertia U p Q = (Q.inertia Gal(Ω/F)).map (μ.toMonoidHom.comp E.toMonoidHom) := by
  intro μ E
  rw [← genericPlaceInertiaHom_range U p Q h]
  apply Subgroup.ext
  intro z
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ.val, σ.property, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨⟨σ, hσ⟩, rfl⟩

/-- Changing the maximal ideal of a fixed geometric normalization changes
the original inertia image by a geometric conjugation. -/
theorem genericPlaceInertia_conjugate_of_maximal
    {K F Ω : Type} [Field K] [Field F] [Algebra K F] [Field Ω]
    (U : Scheme) [IsIntegral U] [Algebra F U.functionField]
    [Algebra U.functionField Ω] [Algebra F Ω] [IsScalarTower F U.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure U.functionField Ω] [IsSepClosure F Ω]
    (p : Place K F) [Algebra p.toValuationSubring Ω] [IsScalarTower p.toValuationSubring F Ω]
    (Q R : Ideal (normalizationCommAlgCat p.toValuationSubring Ω)) [Q.IsMaximal] [R.IsMaximal]
    (h : Function.Surjective (algebraMap F U.functionField)) :
    ∃ a : Aut (fiber (U.genericExtensionMorphism Ω)),
      genericPlaceInertia U p R =
        (genericPlaceInertia U p Q).map (MulAut.conj a).toMonoidHom := by
  let μ := fieldSourceAbsoluteGaloisHom U.functionField Ω (U.fromSpecStalk (genericPoint U))
  let E := AlgEquiv.extendScalarsHomOfSurjective (A := Ω) h
  let q := μ.toMonoidHom.comp E.toMonoidHom
  obtain ⟨σ, _, hσ⟩ := @normalizationInertiaImages_conjugate_of_maximal K F Ω
    _ _ _ _ _ _ p _ _ Q R (inferInstanceAs Q.IsMaximal) (inferInstanceAs R.IsMaximal) _ _ q
  exact ⟨q σ, (genericPlaceInertia_eq_chart_image U p R h).trans
    (hσ.trans (congrArg (fun J => J.map (MulAut.conj (q σ)).toMonoidHom)
      (genericPlaceInertia_eq_chart_image U p Q h).symm))⟩

private theorem normalizationInertiaImages_eq_of_maximal_comm
    {K F Ω : Type} [Field K] [Field F] [Field Ω]
    [Algebra K F] [Algebra F Ω] [IsSepClosure F Ω]
    (w : Place K F) [Algebra w.toValuationSubring Ω]
    [IsScalarTower w.toValuationSubring F Ω]
    (R Q : Ideal (normalizationCommAlgCat w.toValuationSubring Ω))
    [R.IsMaximal] [Q.IsMaximal] {A : Type*} [CommGroup A] (q : Gal(Ω/F) →* A) :
    (R.inertia Gal(Ω/F)).map q = (Q.inertia Gal(Ω/F)).map q := by
  obtain ⟨s, _, hs⟩ := @normalizationInertiaImages_conjugate_of_maximal K F Ω
    _ _ _ _ _ _ w _ _ R Q (inferInstanceAs R.IsMaximal) (inferInstanceAs Q.IsMaximal) A _ q
  have hid : (MulAut.conj (q s)).toMonoidHom = MonoidHom.id A := by
    apply MonoidHom.ext
    intro a
    change q s * a * (q s)⁻¹ = a
    rw [mul_inv_cancel_comm]
  rw [hid, Subgroup.map_id] at hs
  exact hs.symm

private theorem conjAut_trans_symm_of_eq {C : Type*} [Category C]
    {X Y Z : C} (c : X ≅ Z) (t : Y ≅ Z) (x : Aut X) (y : Aut Y)
    (h : c.conjAut x = t.conjAut y) : (c ≪≫ t.symm).conjAut x = y :=
  (Iso.trans_conjAut c t.symm x).trans
    ((congrArg t.symm.conjAut h).trans (t.conjAut.symm_apply_apply y))

private theorem exists_generic_fiber_transport
    (U : Scheme) [IsIntegral U] (I : U ≅ U) (Ω : Type) [Field Ω]
    [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω] :
    let F := U.functionField
    let q := U.fromSpecStalk (genericPoint U)
    let xi := ξ F Ω ≫ q
    let φ := I.hom.functionFieldRingEquivOfIsOpenImmersion
    let μ := fieldSourceAbsoluteGaloisHom F Ω q
    ∃ (a : Ω ≃+* Ω) (ha : ∀ z : F, a (algebraMap F Ω z) = algebraMap F Ω (φ z)),
      ∃ t : fiber (xi ≫ I.hom) ≅ fiber xi,
        ∀ ρ : Gal(Ω/F),
          t.conjAut (fundamentalGroupHom I.hom xi
            (μ (semilinearGaloisConjugate φ a ha ρ))) = μ ρ := by
  intro F q xi φ μ
  obtain ⟨a, ha, hpoint, hconj⟩ := exists_genericPoint_sourceIso_conjugate I Ω
  let T := fiberSourceIso xi (Scheme.Spec.mapIso a.toCommRingCatIso.op)
  let c := eqToIso (congrArg fiber hpoint.symm)
  refine ⟨a, ha, c ≪≫ T.symm, ?_⟩
  intro ρ
  exact conjAut_trans_symm_of_eq c T _ (μ ρ) (hconj ρ)

/-- For one actual geometric fiber comparison, every boundary inertia range
maps to the range under the automorphism of the actual compactification. -/
theorem exists_modelIso_boundaryInertia_fiber_transport
    {K F Ω : Type} [Field K] [Field F] [Algebra K F] [Field Ω]
    (M : CurveModel K F) {U : Scheme} [IsIntegral U]
    (j : U ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    [Algebra F U.functionField]
    (hfield : algebraMap F U.functionField = (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    [Algebra U.functionField Ω] [Algebra F Ω] [IsScalarTower F U.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure U.functionField Ω] [IsSepClosure F Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring F Ω]
    (Q : ∀ p : M.openBoundaryPlaces j, Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]
    (C : M.C ≅ M.C) (hC : C.hom ≫ M.toBase = M.toBase)
    (I : U ≅ U) (hi : I.hom ≫ j = j ≫ C.hom) :
    let xi := U.genericExtensionMorphism Ω
    ∃ t : fiber (xi ≫ I.hom) ≅ fiber xi,
      ∀ {A : Type*} [CommGroup A] (q : Aut (fiber xi) →* A) (v : M.openBoundaryPlaces j),
        let w := boundaryPlaceEquivOfModelIso M M j j C I hi v
        let d := (continuousConjAut t).toMonoidHom.comp (fundamentalGroupHom I.hom xi).toMonoidHom
        ((genericPlaceInertia U v.val (Q v)).map d).map q =
          (genericPlaceInertia U w.val (Q w)).map q := by
  intro xi
  let FU := U.functionField
  let fU := U.fromSpecStalk (genericPoint U)
  let φ := I.hom.functionFieldRingEquivOfIsOpenImmersion
  let e := modelIsoFieldEquiv M M C hC
  obtain ⟨a, ha, t, ht⟩ := exists_generic_fiber_transport U I Ω
  have hSurj : Function.Surjective (algebraMap F FU) := by
    rw [hfield]
    exact j.functionFieldRingEquivOfIsOpenImmersion.surjective.comp M.ffEquiv.surjective
  have he (z : F) : a (algebraMap F Ω z) = algebraMap F Ω (e z) := by
    rw [IsScalarTower.algebraMap_apply F FU Ω, ha,
      modelIsoFieldEquiv_open_square M M j j hj hj hfield hfield C hC I hi,
      ← IsScalarTower.algebraMap_apply F FU Ω]
  let E := AlgEquiv.extendScalarsHomOfSurjective (A := Ω) hSurj
  let s := semilinearGaloisConjugateEquiv e.toRingEquiv a he
  let μ : Gal(Ω/FU) →ₜ* Aut (fiber xi) := fieldSourceAbsoluteGaloisHom FU Ω fU
  let d : Aut (fiber xi) →* Aut (fiber xi) :=
    (continuousConjAut t).toMonoidHom.comp (fundamentalGroupHom I.hom xi).toMonoidHom
  refine ⟨t, ?_⟩
  intro A _ q v w
  change ((genericPlaceInertia U v.val (Q v)).map d).map q =
    (genericPlaceInertia U w.val (Q w)).map q
  have hd (ρ : Gal(Ω/F)) : d (μ (E (s ρ))) = μ (E ρ) := by
    have hE : E (s ρ) = semilinearGaloisConjugate φ a ha (E ρ) := by
      apply AlgEquiv.ext
      intro z
      rfl
    change t.conjAut (fundamentalGroupHom I.hom xi (μ (E (s ρ)))) = μ (E ρ)
    exact (congrArg (fun z => t.conjAut (fundamentalGroupHom I.hom xi (μ z))) hE).trans (ht (E ρ))
  have hplace := boundaryPlaceEquivOfModelIso_fieldPlace M M j j C hC I hi v
  let r := valuationRingEquivOfPlaceEq e v.val w.val hplace
  have hr (z : w.val.toValuationSubring) :
      e.toRingEquiv (algebraMap w.val.toValuationSubring F z) =
        algebraMap v.val.toValuationSubring F (r z) :=
    (valuationRingEquivOfPlaceEq_apply e v.val w.val hplace z).symm
  obtain ⟨R, hR, hRI⟩ := exists_inertia_eq_of_semilinear_lift r e.toRingEquiv a he hr (Q v)
  let : R.IsMaximal := hR
  let γ : Gal(Ω/F) →* Aut (fiber xi) := μ.toMonoidHom.comp E.toMonoidHom
  have hv : genericPlaceInertia U v.val (Q v) = ((Q v).inertia Gal(Ω/F)).map γ :=
    genericPlaceInertia_eq_chart_image U v.val (Q v) hSurj
  have hw : genericPlaceInertia U w.val (Q w) = ((Q w).inertia Gal(Ω/F)).map γ :=
    genericPlaceInertia_eq_chart_image U w.val (Q w) hSurj
  have hmaps : q.comp (d.comp (γ.comp s.toMonoidHom)) = q.comp γ := by
    apply MonoidHom.ext
    intro σ
    exact congrArg q (hd σ)
  calc
    ((genericPlaceInertia U v.val (Q v)).map d).map q =
        (R.inertia Gal(Ω/F)).map (q.comp γ) := by
      rw [hv, ← hRI]
      change ((((R.inertia Gal(Ω/F)).map s.toMonoidHom).map γ).map d).map q = _
      rw [Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
      change (R.inertia Gal(Ω/F)).map (q.comp (d.comp (γ.comp s.toMonoidHom))) = _
      rw [hmaps]
    _ = ((Q w).inertia Gal(Ω/F)).map (q.comp γ) :=
      normalizationInertiaImages_eq_of_maximal_comm w.val R (Q w) (q.comp γ)
    _ = (genericPlaceInertia U w.val (Q w)).map q := by rw [hw, Subgroup.map_map]

end AnabelianGeometry.WeightFiltration
