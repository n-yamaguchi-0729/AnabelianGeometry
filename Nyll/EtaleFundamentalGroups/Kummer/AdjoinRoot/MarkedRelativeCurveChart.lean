/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Nyll.SchemeTheory.Morphisms.OpenImmersionQuotient
public import Nyll.SchemeTheory.FiniteEtale.Algebra.EtaleSection

/-! # Étale coordinates along a marked section of a relative curve -/

public section

noncomputable section

open Polynomial
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace EtaleFundamentalGroups.Kummer

universe u

/-- In an affine standard smooth chart of relative dimension one, the
étale coordinate can be chosen to vanish on the given section. -/
theorem exists_etale_coordinate_vanishing_on_section
    (B A : Type u) [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 B A] (s : A →ₐ[B] B) :
    ∃ g : B[X] →ₐ[B] A, g.Etale ∧ s (g X) = 0 := by
  obtain ⟨φ, hφ⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 B A
  let e := (MvPolynomial.uniqueAlgEquiv B (Fin 1)).symm
  let f := φ.comp e.toAlgHom
  let z := s (f X)
  let τ := Polynomial.taylorEquiv (-z)
  have hf : f.Etale := by
    apply RingHom.Etale.stableUnderComposition
    · exact RingHom.Etale.of_bijective e.bijective
    · exact hφ
  refine ⟨f.comp τ.toAlgHom, ?_, ?_⟩
  · apply RingHom.Etale.stableUnderComposition
    · exact RingHom.Etale.of_bijective τ.bijective
    · exact hf
  · change s (f (Polynomial.taylor (-z) X)) = 0
    rw [Polynomial.taylor_X, map_add, map_add]
    change z + s (f (algebraMap B B[X] (-z))) = 0
    rw [f.commutes, s.commutes]
    exact add_neg_cancel z

/-- The scheme cut out by an étale coordinate is itself étale over the
base, because it is the literal pullback of the zero section. -/
theorem etale_quotient_of_etale_coordinate
    {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    (g : B[X] →ₐ[B] A) (hg : g.Etale) :
    Algebra.Etale B (A ⧸ Ideal.span {g X}) := by
  let I : Ideal B[X] := Ideal.span {X}
  let ε : B[X] →+* B := evalRingHom 0
  have hI : RingHom.ker ε = I := by
    simp only [ker_evalRingHom, map_zero, sub_zero, ε, I]
  let e : B[X] ⧸ I ≃+* B := (Ideal.quotEquivOfEq hI.symm).trans
    (RingHom.quotientKerEquivOfSurjective (eval_surjective (0 : B)))
  let b : B →+* B[X] ⧸ I := (Ideal.Quotient.mk I).comp C
  have hb : e.toRingHom.comp b = RingHom.id B := by
    ext r
    change e ((Ideal.Quotient.mk I) (C r)) = r
    dsimp only [e, RingEquiv.trans_apply]
    rw [Ideal.quotEquivOfEq_mk]
    exact eval_C
  have he : Function.Bijective b := (e.bijective.of_comp_iff' b).mp (by
    change Function.Bijective (e.toRingHom.comp b)
    rw [hb]
    exact Function.bijective_id)
  let J : Ideal A := I.map g.toRingHom
  have hJ : J = Ideal.span {g X} := by
      simp only [Ideal.map_span, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Set.image_singleton, J,
        I]
  let q : B[X] ⧸ I →+* A ⧸ J := Ideal.quotientMap J g.toRingHom Ideal.le_comap_map
  have hq : q.Etale := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom q)).mp
    exact MorphismProperty.of_isPullback (P := @Etale)
      (Stacks.Flatness.isPullback_SpecMap_quotient (CommRingCat.ofHom g.toRingHom) I)
      ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr hg)
  have hfactor : q.comp b = algebraMap B (A ⧸ J) := by
    ext r
    change Ideal.Quotient.mk J (g (C r)) = Ideal.Quotient.mk J (algebraMap B A r)
    exact congrArg (Ideal.Quotient.mk J) (g.commutes r)
  have hEtale : (algebraMap B (A ⧸ J)).Etale :=
    hfactor ▸ RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective he) hq
  rw [← hJ]
  exact RingHom.etale_algebraMap.mp hEtale

/-- The marked section is a clopen component of the scheme cut out by the
coordinate. The remaining components are described by an idempotent,
so they can be excluded from an open chart of the original curve. -/
theorem exists_idempotent_etale_coordinate_section
    {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    (s : A →ₐ[B] B) (g : B[X] →ₐ[B] A) (hg : g.Etale) (hs : s (g X) = 0) :
    let I : Ideal A := Ideal.span {g X}
    ∃ (σ : A ⧸ I →ₐ[B] B) (e : A ⧸ I),
      σ.comp (Ideal.Quotient.mkₐ B I) = s ∧
        IsIdempotentElem e ∧ RingHom.ker σ.toRingHom = Ideal.span {e} := by
  intro I
  have hI : I ≤ RingHom.ker s.toRingHom := Ideal.span_le.mpr <| by
    exact Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hs)
  let σ := Ideal.Quotient.liftₐ I s hI
  have hσ : Function.Surjective σ := fun b ↦ ⟨algebraMap B _ b, σ.commutes b⟩
  have : Algebra.Etale B (A ⧸ I) := etale_quotient_of_etale_coordinate g hg
  obtain ⟨e, he, hker⟩ :=
    (isOpenImmersion_SpecMap_iff_of_surjective (CommRingCat.ofHom σ.toRingHom) hσ).mp
      (σ.isOpenImmersion_SpecMap_of_surjective_of_etale hσ)
  exact ⟨σ, e, rfl, he, hker⟩

/-- After shrinking around the marked section, its actual defining ideal
is generated by the étale coordinate. The principal open contains the
whole section and retains the original étale map to the affine line. -/
theorem exists_away_ker_section_eq_span_etale_coordinate
    {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 B A] (s : A →ₐ[B] B) :
    ∃ (g : B[X] →ₐ[B] A) (d : A), s d = 1 ∧
      let L := Localization.Away d
      ((algebraMap A L).comp g.toRingHom).Etale ∧
        (RingHom.ker s.toRingHom).map (algebraMap A L) =
          Ideal.span {algebraMap A L (g X)} := by
  obtain ⟨g, hg, hz⟩ := exists_etale_coordinate_vanishing_on_section B A s
  let I : Ideal A := Ideal.span {g X}
  obtain ⟨σ, e, hσ, he, hker⟩ := exists_idempotent_etale_coordinate_section s g hg hz
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := I) e
  let d := 1 - r
  let L := Localization.Away d
  let l := algebraMap A L
  have hsplit : RingHom.ker s.toRingHom = Ideal.span {r} ⊔ I := by
    have hs : RingHom.ker s.toRingHom = (RingHom.ker σ.toRingHom).comap (Ideal.Quotient.mk I) := by
      ext x
      change s x = 0 ↔ σ ((Ideal.Quotient.mk I) x) = 0
      rw [← AlgHom.congr_fun hσ x]
      rfl
    rw [hs, hker, ← hr, ← Set.image_singleton (f := Ideal.Quotient.mk I), ← Ideal.map_span,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hrzero : s r = 0 := by
    apply RingHom.mem_ker.mp
    rw [hsplit]
    exact (show Ideal.span {r} ≤ Ideal.span {r} ⊔ I from le_sup_left)
      (Ideal.mem_span_singleton_self r)
  have hl : (l.comp g.toRingHom).Etale :=
    RingHom.Etale.stableUnderComposition _ _ hg
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway d))
  refine ⟨g, d, by simp only [map_sub, map_one, hrzero, sub_zero, d], hl, ?_⟩
  have hprod : d * r ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul, show Ideal.Quotient.mk I d = 1 - e by simp only [map_sub, map_one, hr, d], hr]
    rw [sub_mul, one_mul, he.eq, sub_self]
  have hmem : l r ∈ I.map l := by
    apply (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit (S := L) d)).mp
    rw [← map_mul]
    exact Ideal.mem_map_of_mem l hprod
  change (RingHom.ker s.toRingHom).map l = Ideal.span {l (g X)}
  have hle : Ideal.span {l r} ≤ I.map l := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  rw [hsplit, Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_eq_right.mpr hle]
  simp only [Ideal.map_span, Set.image_singleton, I]

end EtaleFundamentalGroups.Kummer
