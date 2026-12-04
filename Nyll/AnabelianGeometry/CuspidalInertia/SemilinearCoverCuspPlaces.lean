/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SemilinearNormalizationInertia
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPrimeInertiaConjugacy
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.DVRPrimesOverIntegralClosureEqRange

/-! # The semilinear action on points of the finite normalization -/

@[expose] public section

noncomputable section

open AlgebraicCurve IsDedekindDomain KummerTheory SchemeTheory
open AnabelianGeometry.WeightFiltration
open AlgebraicCurves.Valuations.Proofs
open IsDiscreteValuationRing_primesOver_integralClosure_eq_range_of_finrank_le_sum_inertiaDeg
open AlgVert.Primes
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] Place.instIsFractionRingIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  normalizationInertiaImageAction

/-- The prime translated by the original semilinear field action gives
the same translated place on the finite normalization. -/
theorem placeOfPrime_semilinear_of_comap
    {κ F L : Type} [Field κ] [Field F] [Field L]
    [Algebra κ F] [Algebra κ L] [Algebra F L] [IsScalarTower κ F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (v w : Place κ F)
    (g : SemilinearAut κ L)
    (P : HeightOneSpectrum (Place.integralClosureAt L v))
    (Q : HeightOneSpectrum (Place.integralClosureAt L w))
    (e : Place.integralClosureAt L v ≃+* Place.integralClosureAt L w)
    (he : ∀ x : Place.integralClosureAt L v, (e x : L) = g • (x : L))
    (hQ : Q.asIdeal.comap e.toRingHom = P.asIdeal) :
    Place.placeOfPrime Q = g • Place.placeOfPrime P := by
  have hmem (x : Place.integralClosureAt L v) : e x ∈ Q.asIdeal ↔ x ∈ P.asIdeal := by
    rw [← hQ]
    rfl
  apply Place.ext
  ext x
  change x ∈ (Place.placeOfPrime Q).toValuationSubring ↔
    x ∈ g • (Place.placeOfPrime P).toValuationSubring
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, Place.placeOfPrime_toValuationSubring,
    Place.placeOfPrime_toValuationSubring, mem_valuationSubringAtPrime_iff,
    mem_valuationSubringAtPrime_iff]
  constructor
  · rintro ⟨a, s, hs, hx⟩
    refine ⟨e.symm a, e.symm s, ?_, ?_⟩
    · intro hm
      exact hs ((e.apply_symm_apply s) ▸ (hmem (e.symm s)).mpr hm)
    · change (g⁻¹ • x) * (e.symm s : L) = (e.symm a : L)
      apply (MulAction.bijective g).injective
      change g • ((g⁻¹ • x) * (e.symm s : L)) = g • (e.symm a : L)
      rw [smul_mul', smul_inv_smul, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply]
      exact hx
  · rintro ⟨a, s, hs, hx⟩
    refine ⟨e a, e s, fun h => hs ((hmem s).mp h), ?_⟩
    change x * (e s : L) = (e a : L)
    rw [he s, he a]
    have h := congrArg (g • ·) hx
    change g • ((g⁻¹ • x) * (s : L)) = g • (a : L) at h
    rw [smul_mul', smul_inv_smul] at h
    exact h

/-- The semilinear source lift transports cusp inertia and the
corresponding extending place by the same absolute prime translate. -/
theorem exists_semilinearCover_cuspPrime_translate
    {κ F L Ω : Type} [Field κ] [Field F] [Field L] [Field Ω]
    [Algebra κ F] [Algebra κ L] [Algebra F L] [IsScalarTower κ F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsSepClosure F Ω]
    (v w : Place κ F) [Algebra v.toValuationSubring Ω] [Algebra w.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring F Ω] [IsScalarTower w.toValuationSubring F Ω]
    [IsScalarTower v.toValuationSubring L Ω] [IsScalarTower w.toValuationSubring L Ω]
    (r : v.toValuationSubring ≃+* w.toValuationSubring)
    (f : F ≃+* F) (g : SemilinearAut κ L) (a : Ω ≃+* Ω)
    (hf : ∀ x : F, a (algebraMap F Ω x) = algebraMap F Ω (f x))
    (hg : ∀ x : L, a (algebraMap L Ω x) = algebraMap L Ω ((SemilinearAut.toRingAut g) x))
    (hr : ∀ x : v.toValuationSubring,
      f (algebraMap v.toValuationSubring F x) = algebraMap w.toValuationSubring F (r x))
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsMaximal]
    (Q' : Ideal (integralClosure w.toValuationSubring Ω)) [Q'.IsMaximal] :
    ∃ δ : Gal(Ω/F),
      (Q.inertia Gal(Ω/F)).map (semilinearGaloisConjugateEquiv f a hf).toMonoidHom =
        (δ • Q').inertia Gal(Ω/F) ∧
      ∀ (P : HeightOneSpectrum (Place.integralClosureAt L v))
        (P' : HeightOneSpectrum (Place.integralClosureAt L w)),
        P.asIdeal = absoluteNormalizationPrimeContraction
          (A := v.toValuationSubring) (L := L) (Omega := Ω) Q →
        P'.asIdeal = absoluteNormalizationPrimeContraction
          (A := w.toValuationSubring) (L := L) (Omega := Ω) (δ • Q') →
        Place.placeOfPrime P' = g • Place.placeOfPrime P := by
  let A := v.toValuationSubring
  let B := w.toValuationSubring
  have hrL (x : A) : (SemilinearAut.toRingAut g) (algebraMap A L x) =
      algebraMap B L (r x) := by
    apply (algebraMap L Ω).injective
    calc
      algebraMap L Ω ((SemilinearAut.toRingAut g) (algebraMap A L x)) =
          a (algebraMap L Ω (algebraMap A L x)) := (hg _).symm
      _ = a (algebraMap F Ω (algebraMap A F x)) := congrArg a
        ((IsScalarTower.algebraMap_apply A L Ω x).symm.trans
          (IsScalarTower.algebraMap_apply A F Ω x))
      _ = algebraMap F Ω (algebraMap B F (r x)) :=
        (hf _).trans (congrArg (algebraMap F Ω) (hr x))
      _ = algebraMap L Ω (algebraMap B L (r x)) :=
        (IsScalarTower.algebraMap_apply B F Ω (r x)).symm.trans
          (IsScalarTower.algebraMap_apply B L Ω (r x))
  obtain ⟨eL, eΩ, heL, heΩ, he⟩ :=
    exists_normalizationContraction_semilinear r (SemilinearAut.toRingAut g) a hrL hg
  let R := Q.comap eΩ.symm.toRingHom
  let : R.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective eΩ.symm.toRingHom eΩ.symm.surjective (K := Q)
  have hQR : R.comap eΩ.toRingHom = Q := by
    ext x
    change eΩ.symm (eΩ x) ∈ Q ↔ x ∈ Q
    rw [eΩ.symm_apply_apply]
  obtain ⟨δ, hδ⟩ := exists_smul_absoluteNormalizationPrime_eq w Q' R
  refine ⟨δ, ?_, ?_⟩
  · have h := normalizationInertia_map_of_semilinear_comap f a hf eΩ heΩ R
    change ((R.comap eΩ.toRingHom).inertia Gal(Ω/F)).map
      (semilinearGaloisConjugateEquiv f a hf).toMonoidHom = R.inertia Gal(Ω/F) at h
    rw [hQR] at h
    exact h.trans (congrArg (fun J : Ideal (integralClosure B Ω) => J.inertia Gal(Ω/F)) hδ.symm)
  · intro P P' hP hP'
    apply placeOfPrime_semilinear_of_comap v w g P P' eL (fun x => heL x)
    rw [hP', hδ, hP, ← he R, hQR]

end EtaleFundamentalGroups.Inertia
