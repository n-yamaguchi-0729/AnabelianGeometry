module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.FieldChartBoundaryPrimeTransport
public import Nyll.AnabelianGeometry.WeightFiltration.ModelIsoPlaceComparison
public import Nyll.AnabelianGeometry.WeightFiltration.SchemeIsoBoundaryInertia

/-!
# Two charts of the same original geometric place

Expressing the original place in either coordinate field yields the same
inertia in a commutative image of the original geometric fundamental group.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve SchemeTheory EtaleFundamentalGroups.Inertia
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral placeBaseAmbientAlgebra placeBaseAmbientTower

private theorem genericPlaceInertia_map_eq_of_same_place
    {K Ω : Type} [Field K] [Field Ω] (X : Scheme) [IsIntegral X]
    [Algebra K X.functionField] [Algebra X.functionField Ω]
    [IsSepClosure X.functionField Ω] [IsSepClosed Ω]
    (v w : Place K X.functionField) (h : v = w)
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω))
    (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω))
    (hQ : Q.IsMaximal) (hR : R.IsMaximal)
    {A : Type*} [CommGroup A] (ρ : π₁ᵉᵗ(X.genericExtensionMorphism Ω) →* A) :
    (genericPlaceInertia X v Q).map ρ = (genericPlaceInertia X w R).map ρ := by
  subst w
  let _ := hQ
  let _ := hR
  exact genericPlaceInertia_commutative_image_independent X v Q R ρ

/-- The original place, identified through two coordinate fields, has the
same original inertia image in every commutative target. -/
theorem genericPlaceInertia_commutative_image_same_original_place
    {K F L Ω : Type} [Field K] [Field F] [Field L] [Field Ω]
    (X : Scheme) [IsIntegral X]
    [Algebra K F] [Algebra K L] [Algebra K X.functionField]
    [Algebra F X.functionField] [Algebra L X.functionField]
    [Algebra X.functionField Ω] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F X.functionField Ω] [IsScalarTower L X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω] [IsSepClosure L Ω]
    (e : F ≃ₐ[K] X.functionField) (a : L ≃ₐ[K] X.functionField)
    (he : ∀ x, e x = algebraMap F X.functionField x)
    (ha : ∀ x, a x = algebraMap L X.functionField x)
    (v : Place K F) (w : Place K L)
    (hvw : Place.congrRingEquiv e.toRingEquiv e.commutes v =
      Place.congrRingEquiv a.toRingEquiv a.commutes w)
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω))
    (R : Ideal (normalizationCommAlgCat w.toValuationSubring Ω))
    [Q.IsMaximal] [R.IsMaximal]
    {A : Type*} [CommGroup A] (ρ : π₁ᵉᵗ(X.genericExtensionMorphism Ω) →* A) :
    (genericPlaceInertia X v Q).map ρ = (genericPlaceInertia X w R).map ρ := by
  obtain ⟨Q', hQ', hQ⟩ := exists_fieldChart_normalizationPrime_same_inertia X e he v Q
  obtain ⟨R', hR', hR⟩ := exists_fieldChart_normalizationPrime_same_inertia X a ha w R
  rw [hQ, hR]
  exact genericPlaceInertia_map_eq_of_same_place X _ _ hvw Q' R' hQ' hR' ρ

private theorem place_congr_chart_comp
    {K F L A : Type} [Field K] [Field F] [Field L] [Field A]
    [Algebra K F] [Algebra K L] [Algebra K A]
    (a : F ≃ₐ[K] L) (b : L ≃ₐ[K] A) (v : Place K F) :
    Place.congrRingEquiv b.toRingEquiv b.commutes
        (Place.congrRingEquiv a.toRingEquiv a.commutes v) =
      Place.congrRingEquiv (a.trans b).toRingEquiv (a.trans b).commutes v := by
  apply Place.ext
  apply SetLike.ext
  intro z
  simp only [Place.congrRingEquiv_toValuationSubring, ValuationSubring.mem_comap]
  rfl

/-- Changing the projective coordinates of the same geometric open sends
each boundary place to one with the same commutative inertia image. -/
theorem genericPlaceInertia_commutative_image_of_coordinateChange
    {K F L Ω : Type} [Field K] [Field F] [Field L] [Field Ω]
    [Algebra K F] [Algebra K L] (M : CurveModel K F) (N : CurveModel K L)
    (X : Scheme) [IsIntegral X] [Algebra K X.functionField]
    [Algebra F X.functionField] [Algebra L X.functionField]
    [Algebra X.functionField Ω] [Algebra F Ω] [Algebra L Ω]
    [IsScalarTower F X.functionField Ω] [IsScalarTower L X.functionField Ω]
    [IsSepClosed Ω] [IsSepClosure X.functionField Ω] [IsSepClosure F Ω] [IsSepClosure L Ω]
    (j : X ⟶ M.C) (l : X ⟶ N.C) (hj : DenseRange j) (hl : DenseRange l)
    (hfieldj : algebraMap F X.functionField = (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
    (hfieldl : algebraMap L X.functionField = (l.functionFieldMap hl).comp N.ffEquiv.toRingHom)
    (C : M.C ≅ N.C) (hC : C.hom ≫ N.toBase = M.toBase) (hchart : l = j ≫ C.hom)
    (e : F ≃ₐ[K] X.functionField) (a : L ≃ₐ[K] X.functionField)
    (he : ∀ x, e x = algebraMap F X.functionField x)
    (ha : ∀ x, a x = algebraMap L X.functionField x)
    (v : M.openBoundaryPlaces j) :
    let I := Iso.refl X
    let hI := (Category.id_comp l).trans hchart
    let w := boundaryPlaceEquivOfModelIso M N j l C I hI v
    ∀ (Q : Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω))
      (R : Ideal (normalizationCommAlgCat w.val.toValuationSubring Ω))
      [Q.IsMaximal] [R.IsMaximal]
      {A : Type*} [CommGroup A] (ρ : π₁ᵉᵗ(X.genericExtensionMorphism Ω) →* A),
      (genericPlaceInertia X v.val Q).map ρ = (genericPlaceInertia X w.val R).map ρ := by
  intro I hI w Q R hQ hR A hA ρ
  let b := modelIsoFieldEquiv M N C hC
  let hCd : DenseRange C.hom := C.hom.homeomorph.surjective.denseRange
  have hmaps : (j.functionFieldMap hj).comp (C.hom.functionFieldMap hCd) =
      l.functionFieldMap hl := by
    rw [EtaleFundamentalGroups.functionFieldMap_comp_of_dense]
    congr 1
    exact hchart.symm
  have hComp : b.trans e = a := by
    apply AlgEquiv.ext
    intro z
    change e (b z) = a z
    rw [he, ha, hfieldj, hfieldl]
    change j.functionFieldMap hj (M.ffEquiv (b z)) = l.functionFieldMap hl (N.ffEquiv z)
    have hb : M.ffEquiv (b z) = C.hom.functionFieldMap hCd (N.ffEquiv z) :=
      M.ffEquiv.apply_symm_apply _
    rw [hb]
    exact DFunLike.congr_fun hmaps (N.ffEquiv z)
  have hplace : Place.congrRingEquiv b.toRingEquiv b.commutes w.val = v.val :=
    boundaryPlaceEquivOfModelIso_fieldPlace M N j l C hC I hI v
  have hvw : Place.congrRingEquiv e.toRingEquiv e.commutes v.val =
      Place.congrRingEquiv a.toRingEquiv a.commutes w.val :=
    (congrArg (Place.congrRingEquiv e.toRingEquiv e.commutes) hplace.symm).trans
      ((place_congr_chart_comp b e w.val).trans
        (congrArg (fun t : L ≃ₐ[K] X.functionField =>
          Place.congrRingEquiv t.toRingEquiv t.commutes w.val) hComp))
  exact genericPlaceInertia_commutative_image_same_original_place X e a he ha
    v.val w.val hvw Q R ρ

end AnabelianGeometry.WeightFiltration
