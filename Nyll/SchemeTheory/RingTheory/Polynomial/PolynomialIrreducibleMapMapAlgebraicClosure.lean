/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic

public import Nyll.SchemeTheory.RingTheory.FieldExtensions.SeparableConstantsTensor
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import StacksFrontier.RingTheory.GeometricallyIntegral.HypersurfaceFibreIrreducibility0559

/-!
# Absolute irreducibility over a relatively separably closed field

Use an extra variable to identify the hypersurface with a multivariate quotient.
Stacks supplies its scalar extension. Separability controls the radical after
passing to the fraction field, and monicity contracts it back to the original ring.
-/

@[expose] public section

namespace AlgebraicCurves.Foundations.Polynomial.Proofs.SeparableAbsoluteIrreducibility

open _root_.Polynomial
open scoped TensorProduct



namespace P2mAbsIrred

universe u v

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] {d : ℕ}

section StageA

variable (x : Fin d → L) (hx : AlgebraicIndependent K x) (y : L)
  (F : (MvPolynomial (Fin d) K)[X]) (hFm : F.Monic)
  (hFirr : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) K)
    (FractionRing (MvPolynomial (Fin d) K)))))
  (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0)

include hx hFm hFirr hroot in
lemma dvd_of_eval₂_eq_zero (G : (MvPolynomial (Fin d) K)[X])
    (hG : G.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    F ∣ G := by
  let A := MvPolynomial (Fin d) K
  let : Algebra A L := (MvPolynomial.aeval x : A →ₐ[K] L).toRingHom.toAlgebra
  have : Module.IsTorsionFree A L := Module.isTorsionFree_iff_algebraMap_injective.mpr hx
  have root : aeval y F = 0 := hroot
  have integral : IsIntegral A y := ⟨F, hFm, root⟩
  have irr : Irreducible F := hFm.isPrimitive.irreducible_of_irreducible_map_of_injective
    (IsFractionRing.injective A (FractionRing A)) hFirr
  have eq := (minpoly.irreducible integral).associated_of_dvd irr
    (minpoly.isIntegrallyClosed_dvd integral root)
  exact eq.symm.dvd.trans (minpoly.isIntegrallyClosed_dvd integral (p := G) hG)

end StageA

variable (K) in
/-- An algebraic closure of the coefficient field. -/
abbrev Kb : Type u := AlgebraicClosure K

/-- The polynomial after extension of the coefficient field. -/
noncomputable abbrev Fb (F : (MvPolynomial (Fin d) K)[X]) : (MvPolynomial (Fin d) (Kb K))[X] :=
  F.map (MvPolynomial.map (algebraMap K (Kb K)))

/-- The hypersurface algebra over the algebraic closure. -/
abbrev Qb (F : (MvPolynomial (Fin d) K)[X]) : Type u :=
  (MvPolynomial (Fin d) (Kb K))[X] ⧸ Ideal.span {Fb F}

attribute [local instance 2000] Semiring.toAddCommMonoid Algebra.toModule

private noncomputable def extendHypersurface (F : (MvPolynomial (Fin d) K)[X]) :
    ((MvPolynomial (Fin d) K)[X] ⧸ Ideal.span {F}) ⊗[K] Kb K ≃+* Qb F := by
  let e := MvPolynomial.optionEquivLeft K (Fin d)
  let b := MvPolynomial.optionEquivLeft (Kb K) (Fin d)
  let P := e.symm F
  let P' := P.map (algebraMap K (Kb K))
  have image : b P' = Fb F := by
    have compat : b P' = (e P).map (MvPolynomial.map (algebraMap K (Kb K))) := by
      ext : 1
      apply Finsupp.ext
      intro i
      apply MvPolynomial.ext
      intro m
      simp only [e, b, P', MvPolynomial.optionEquivLeft_coeff_coeff, coeff_map,
        MvPolynomial.coeff_map]
    exact compat.trans (congrArg (Polynomial.map (MvPolynomial.map (algebraMap K (Kb K))))
      (e.apply_symm_apply F))
  let iso := Ideal.quotientEquivAlg (Ideal.span {F}) (Ideal.span {P}) e.symm
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  let iso' := Ideal.quotientEquiv (Ideal.span {P'}) (Ideal.span {Fb F}) b.toRingEquiv
    (by rw [Ideal.map_span, Set.image_singleton]
        exact congrArg (fun t => Ideal.span {t}) image.symm)
  exact (Algebra.TensorProduct.congr iso (AlgEquiv.refl : Kb K ≃ₐ[K] Kb K)).toRingEquiv.trans
    ((MvPolynomial.quotientSpanTensorRingEquiv K (Option (Fin d)) (Kb K) P).trans iso')

lemma nilradical_Qb_isPrime (hsc : ∀ θ : L, IsSeparable K θ → θ ∈ (algebraMap K L).range)
    (x : Fin d → L) (hx : AlgebraicIndependent K x) (y : L)
    (F : (MvPolynomial (Fin d) K)[X]) (hFm : F.Monic)
    (hFirr : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))))
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    (nilradical (Qb F)).IsPrime := by
  let ev : (MvPolynomial (Fin d) K)[X] →ₐ[K] L :=
    Polynomial.aevalTower (MvPolynomial.aeval x) y
  have kernel : Ideal.span {F} = RingHom.ker ev.toRingHom := by
    apply le_antisymm
    · exact (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hroot)
    · intro g hg
      exact Ideal.mem_span_singleton.mpr
        (dvd_of_eval₂_eq_zero x hx y F hFm hFirr hroot g (RingHom.mem_ker.mp hg))
  let toKernel := Ideal.quotientEquivAlgOfEq K kernel
  let embed := (Ideal.kerLiftAlg ev).comp toKernel.toAlgHom
  have inj : Function.Injective embed := (Ideal.kerLiftAlg_injective ev).comp toKernel.injective
  let tensor := Algebra.TensorProduct.map embed (AlgHom.id K (Kb K))
  have inject : Function.Injective tensor := by
    intro a b eq
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := Kb K) embed.toLinearMap inj
    exact eq
  let f := tensor.toRingHom.comp (extendHypersurface F).symm.toRingHom
  have faithful : Function.Injective f := inject.comp (extendHypersurface F).symm.injective
  have : (nilradical (L ⊗[K] Kb K)).IsPrime :=
    Algebra.TensorProduct.nilradical_isPrime_of_isAlgebraic_of_forall_isSeparable_mem_range
      K L (Kb K) hsc
  have contract := Ideal.comap_isPrime (nilradical (L ⊗[K] Kb K)) f
  have h : Ideal.comap f (nilradical (L ⊗[K] Kb K)) = nilradical (Qb F) := by
    ext x
    rw [Ideal.mem_comap, mem_nilradical, mem_nilradical]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, faithful (by rw [map_pow, hn, map_zero])⟩
    · exact fun hx => hx.map f
  rw [h] at contract
  exact contract

/-- The fraction field over the algebraic closure. -/
abbrev Mb (K : Type u) [Field K] (d : ℕ) : Type u := FractionRing (MvPolynomial (Fin d) (Kb K))

lemma separable_Fb (F : (MvPolynomial (Fin d) K)[X])
    (hFsep : (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))).Separable) :
    ((Fb F).map (algebraMap (MvPolynomial (Fin d) (Kb K)) (Mb K d))).Separable := by
  let c := MvPolynomial.map (σ := Fin d) (algebraMap K (Kb K))
  have inj : Function.Injective c :=
    MvPolynomial.map_injective _ (algebraMap K (Kb K)).injective
  let extend : FractionRing (MvPolynomial (Fin d) K) →+* Mb K d := IsFractionRing.map inj
  have lift : extend.comp (algebraMap _ (FractionRing (MvPolynomial (Fin d) K))) =
      (algebraMap _ (Mb K d)).comp c := by
    unfold extend IsFractionRing.map
    exact IsLocalization.map_comp _
  have sep : ((F.map (algebraMap _ (FractionRing (MvPolynomial
    (Fin d) K)))).map extend).Separable :=
    hFsep.map
  rw [Polynomial.map_map, lift] at sep
  rw [Fb, Polynomial.map_map]
  exact sep

lemma isReduced_Qb (F : (MvPolynomial (Fin d) K)[X]) (hFm : F.Monic)
    (hFsep : (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))).Separable) :
    IsReduced (Qb F) := by
  let c := algebraMap (MvPolynomial (Fin d) (Kb K)) (Mb K d)
  let J := Ideal.span {(Fb F).map c}
  have radical : J.IsRadical := isRadical_iff_span_singleton.mp
    (separable_Fb F hFsep).squarefree.isRadical
  have contract : Ideal.span {Fb F} = J.comap (Polynomial.mapRingHom c) := by
    ext G
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, Polynomial.coe_mapRingHom]
    exact (Polynomial.map_dvd_map _ (IsFractionRing.injective _ (Mb K d))
      (hFm.map (MvPolynomial.map (algebraMap K (Kb K))))).symm.trans
        Ideal.mem_span_singleton.symm
  exact (Ideal.isRadical_iff_quotient_reduced _).mp
    (contract.symm ▸ Ideal.IsRadical.comap (Polynomial.mapRingHom c) radical :
      (Ideal.span {Fb F}).IsRadical)

theorem main (hsc : ∀ θ : L, IsSeparable K θ → θ ∈ (algebraMap K L).range)
    (x : Fin d → L) (hx : AlgebraicIndependent K x) (y : L)
    (F : (MvPolynomial (Fin d) K)[X]) (hFm : F.Monic)
    (hFirr : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))))
    (hFsep : (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))).Separable)
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    Irreducible (F.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))) := by
  have : IsReduced (Qb F) := isReduced_Qb F hFm hFsep
  have : (⊥ : Ideal (Qb F)).IsPrime := by
    change (0 : Ideal (Qb F)).IsPrime
    rw [← nilradical_eq_zero (Qb F)]
    exact nilradical_Qb_isPrime hsc x hx y F hFm hFirr hroot
  have prime := Ideal.comap_isPrime (⊥ : Ideal (Qb F)) (Ideal.Quotient.mk (Ideal.span {Fb F}))
  rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at prime
  exact ((Ideal.span_singleton_prime (show Fb F ≠ 0 from (hFm.map _).ne_zero)).mp prime).irreducible

end P2mAbsIrred

end AlgebraicCurves.Foundations.Polynomial.Proofs.SeparableAbsoluteIrreducibility

namespace Polynomial

open _root_.AlgebraicCurves.Foundations.Polynomial.Proofs.SeparableAbsoluteIrreducibility
open _root_.Polynomial
open scoped _root_.TensorProduct
universe u v


theorem irreducible_map_map_algebraicClosure_of_separable_of_forall_isSeparable_mem_range
    {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    (hsc : ∀ θ : L, IsSeparable K θ → θ ∈ (algebraMap K L).range)
    {d : ℕ} (x : Fin d → L) (hx : AlgebraicIndependent K x) (y : L)
    (F : Polynomial (MvPolynomial (Fin d) K)) (hFm : F.Monic)
    (hFirr : Irreducible (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))))
    (hFsep : (F.map (algebraMap (MvPolynomial (Fin d) K)
      (FractionRing (MvPolynomial (Fin d) K)))).Separable)
    (hroot : F.eval₂ (MvPolynomial.aeval x : MvPolynomial (Fin d) K →ₐ[K] L).toRingHom y = 0) :
    Irreducible (F.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))) :=
  P2mAbsIrred.main hsc x hx y F hFm hFirr hFsep hroot
end Polynomial
