/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.SemilinearCoverCuspPlaces
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspRecognitionTransport
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspOrbitNaturality
public import Nyll.EtaleFundamentalGroups.Inertia.InertiaConjugateImage
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPrimeInertiaConjugacy

/-! # The source action on retained orbits and covering places -/

@[expose] public section

noncomputable section

open AlgebraicCurve IsDedekindDomain KummerTheory SchemeTheory
open AnabelianGeometry.WeightFiltration
open EtaleFundamentalGroups.Inertia
open scoped Pointwise

namespace AnabelianGeometry.CuspidalInertia

attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  normalizationInertiaImageAction

section AbsoluteInertia

attribute [local instance] normalizationCommAlgGaloisAction

/-- The literal source action maps the distinguished inertia at a cusp
to the inertia at its coefficient translate, after a geometric change
of the original lift. -/
theorem cuspLift_conj_of_semilinear
    {κ F Ω : Type} [Field κ] [Field F] [Field Ω] [Algebra κ F]
    [Algebra F Ω] [IsSepClosure F Ω]
    {E : Type*} [Group E]
    (q : Gal(Ω/F) →* E) (b : E)
    (v w : Place κ F) [Algebra v.toValuationSubring Ω] [Algebra w.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring F Ω] [IsScalarTower w.toValuationSubring F Ω]
    (r : v.toValuationSubring ≃+* w.toValuationSubring)
    (f : F ≃+* F) (a : Ω ≃+* Ω)
    (hf : ∀ x : F, a (algebraMap F Ω x) = algebraMap F Ω (f x))
    (hr : ∀ x : v.toValuationSubring,
      f (algebraMap v.toValuationSubring F x) = algebraMap w.toValuationSubring F (r x))
    (hcom : ∀ ρ : Gal(Ω/F), q (semilinearGaloisConjugateEquiv f a hf ρ) =
      b * q ρ * b⁻¹)
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsMaximal]
    (Q' : Ideal (normalizationCommAlgCat w.toValuationSubring Ω)) [Q'.IsMaximal] :
    ∃ ρ : Gal(Ω/F),
      (((Q.inertia Gal(Ω/F)).map q).map (MulAut.conj (q ρ)).toMonoidHom).map
        (MulAut.conj b).toMonoidHom = (Q'.inertia Gal(Ω/F)).map q := by
  obtain ⟨R₀, hR, hRI⟩ := exists_inertia_eq_of_semilinear_lift r f a hf hr Q'
  let R : Ideal (integralClosure v.toValuationSubring Ω) := R₀
  let Q₀ : Ideal (integralClosure v.toValuationSubring Ω) := Q
  let : R.IsMaximal := hR
  let : Q₀.IsMaximal := inferInstanceAs Q.IsMaximal
  obtain ⟨ρ, hρ₀⟩ := exists_smul_absoluteNormalizationPrime_eq v Q₀ R
  have hρ : ρ • Q = R₀ := hρ₀
  have hR' : ((ρ • Q).inertia Gal(Ω/F)).map
      (semilinearGaloisConjugateEquiv f a hf).toMonoidHom = Q'.inertia Gal(Ω/F) :=
    (congrArg (fun J : Ideal (normalizationCommAlgCat v.toValuationSubring Ω) =>
      (J.inertia Gal(Ω/F)).map (semilinearGaloisConjugateEquiv f a hf).toMonoidHom) hρ).trans hRI
  have hgroup : (MulAut.conj b).toMonoidHom.comp q =
      q.comp (semilinearGaloisConjugateEquiv f a hf).toMonoidHom :=
    MonoidHom.ext (fun z => (hcom z).symm)
  have hmove : ((Q.inertia Gal(Ω/F)).map q).map (MulAut.conj (q ρ)).toMonoidHom =
      ((ρ • Q).inertia Gal(Ω/F)).map q := (inertia_smul_map Q ρ q).symm
  refine ⟨ρ, (congrArg (Subgroup.map (MulAut.conj b).toMonoidHom) hmove).trans ?_⟩
  rw [Subgroup.map_map, hgroup, ← Subgroup.map_map, hR']

end AbsoluteInertia

/-- The normalization marking intertwines the action of the same
semilinear source lift on the arithmetic inertia orbit and the actual
place of the finite covering field. -/
theorem cuspCoverOrbit_place_source_action
    {κ F L Ω : Type} [Field κ] [Field F] [Field L] [Field Ω]
    [Algebra κ F] [Algebra κ L] [Algebra F L] [IsScalarTower κ F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsSepClosure F Ω]
    {E S : Type*} [Group E] (G H : Subgroup E) (I : S → Subgroup E)
    (hI : ∀ (a : E) (J : Subgroup E), J ∈ arithmeticCuspLifts G I →
      J.map (MulAut.conj a).toMonoidHom ∈ arithmeticCuspLifts G I)
    (q : Gal(Ω/F) →* E) (b : E) (hb : b ∈ Subgroup.normalizer (H : Set E))
    (v w : Place κ F) [Algebra v.toValuationSubring Ω] [Algebra w.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring F Ω] [IsScalarTower w.toValuationSubring F Ω]
    [IsScalarTower v.toValuationSubring L Ω] [IsScalarTower w.toValuationSubring L Ω]
    (r : v.toValuationSubring ≃+* w.toValuationSubring)
    (f : F ≃+* F) (g : SemilinearAut κ L) (a : Ω ≃+* Ω)
    (hf : ∀ x : F, a (algebraMap F Ω x) = algebraMap F Ω (f x))
    (hg : ∀ x : L, a (algebraMap L Ω x) = algebraMap L Ω ((SemilinearAut.toRingAut g) x))
    (hr : ∀ x : v.toValuationSubring,
      f (algebraMap v.toValuationSubring F x) = algebraMap w.toValuationSubring F (r x))
    (hcom : ∀ ρ : Gal(Ω/F), q (semilinearGaloisConjugateEquiv f a hf ρ) =
      b * q ρ * b⁻¹)
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsMaximal]
    (Q' : Ideal (integralClosure w.toValuationSubring Ω)) [Q'.IsMaximal]
    (t t' : arithmeticCuspLifts G I)
    (ht : t.val = (Q.inertia Gal(Ω/F)).map q)
    (ht' : t'.val = (Q'.inertia Gal(Ω/F)).map q) :
    let : MulAction E (arithmeticCuspLifts G I) := arithmeticCuspLiftAction G I hI
    ∀ B : MulAction.orbitRel.Quotient H (arithmeticCuspLifts G I) → Place κ L,
      (∀ ρ : Gal(Ω/F), ∃ P : HeightOneSpectrum (Place.integralClosureAt L v),
        P.asIdeal = absoluteNormalizationPrimeContraction
          (A := v.toValuationSubring) (L := L) (Omega := Ω) (ρ • Q) ∧
        B (Quotient.mk (MulAction.orbitRel H (arithmeticCuspLifts G I)) (q ρ • t)) =
          Place.placeOfPrime P) →
      (∀ δ : Gal(Ω/F), ∃ P : HeightOneSpectrum (Place.integralClosureAt L w),
        P.asIdeal = absoluteNormalizationPrimeContraction
          (A := w.toValuationSubring) (L := L) (Omega := Ω) (δ • Q') ∧
        B (Quotient.mk (MulAction.orbitRel H (arithmeticCuspLifts G I)) (q δ • t')) =
          Place.placeOfPrime P) →
      ∀ ρ : Gal(Ω/F),
        let x := Quotient.mk (MulAction.orbitRel H (arithmeticCuspLifts G I)) (q ρ • t)
        B (cuspOrbitTranslate H b hb x) = g • B x := by
  intro act B hv hw ρ x
  let Q₀ := ρ • Q
  let : Q₀.IsMaximal := by
    change (ρ • Q).IsMaximal
    rw [Ideal.pointwise_smul_eq_comap]
    let e := MulSemiringAction.toRingAut Gal(Ω/F) (integralClosure v.toValuationSubring Ω) ρ
    exact Ideal.comap_isMaximal_of_surjective e.symm.toRingHom e.symm.surjective (K := Q)
  obtain ⟨δ, hδ, hp⟩ :=
    exists_semilinearCover_cuspPrime_translate v w r f g a hf hg hr Q₀ Q'
  have hsource : (q ρ • t : arithmeticCuspLifts G I).val = (Q₀.inertia Gal(Ω/F)).map q := by
    change t.val.map (MulAut.conj (q ρ)).toMonoidHom = _
    exact (congrArg (fun J => J.map (MulAut.conj (q ρ)).toMonoidHom) ht).trans
      (inertia_smul_map Q ρ q).symm
  have htarget : (q δ • t' : arithmeticCuspLifts G I).val =
      ((δ • Q').inertia Gal(Ω/F)).map q := by
    change t'.val.map (MulAut.conj (q δ)).toMonoidHom = _
    exact (congrArg (fun J => J.map (MulAut.conj (q δ)).toMonoidHom) ht').trans
      (inertia_smul_map Q' δ q).symm
  have hgroup : (MulAut.conj b).toMonoidHom.comp q =
      q.comp (semilinearGaloisConjugateEquiv f a hf).toMonoidHom :=
    MonoidHom.ext (fun z => (hcom z).symm)
  have hpoint : b • (q ρ • t) = q δ • t' := by
    apply Subtype.ext
    change (q ρ • t : arithmeticCuspLifts G I).val.map (MulAut.conj b).toMonoidHom = _
    rw [hsource, htarget, Subgroup.map_map, hgroup, ← Subgroup.map_map]
    exact congrArg (fun J : Subgroup Gal(Ω/F) => J.map q) hδ
  obtain ⟨P, hP, hx⟩ := hv ρ
  obtain ⟨P', hP', hx'⟩ := hw δ
  change B (Quotient.mk (MulAction.orbitRel H (arithmeticCuspLifts G I)) (b • (q ρ • t))) =
    g • B (Quotient.mk (MulAction.orbitRel H (arithmeticCuspLifts G I)) (q ρ • t))
  rw [hpoint, hx, hx']
  exact hp P P' hP hP'

end AnabelianGeometry.CuspidalInertia
