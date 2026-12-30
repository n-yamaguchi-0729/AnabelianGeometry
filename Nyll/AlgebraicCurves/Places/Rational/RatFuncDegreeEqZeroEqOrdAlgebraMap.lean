/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.FieldTheory.RatFunc.Basic

import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.Inversion

/-!
# The degree of a principal divisor on the rational function field

The finite places correspond to monic irreducible polynomials. Stacks Tag 02RU cancels their
weighted orders with the order at infinity.
-/

@[expose] public section

namespace AlgebraicCurve.RationalFunctionField

open IsDedekindDomain Polynomial WithZero
open scoped Polynomial

private theorem ord_finitePlace_eq_stacks {K : Type*} [Field K] [DecidableEq K]
    {p : K[X]} (hp : Irreducible p) (hpm : p.Monic) {f : RatFunc K} (hf : f ≠ 0) :
    (finitePlace K hp).ord f = Stacks.Chow.ordAt p f := by
  let w := heightOneSpectrumOfIrreducible K hp
  have hspan : w.asIdeal = Ideal.span {p} := rfl
  have hpoly (q : K[X]) (hq : q ≠ 0) :
      (finitePlace K hp).ord (algebraMap K[X] (RatFunc K) q) = (multiplicity p q : ℤ) := by
    change (Place.ofHeightOneSpectrum (K := K) w).ord _ = _
    exact ord_ofHeightOneSpectrum_algebraMap_eq_multiplicity w hspan hq
  have hden := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have hprod := (finitePlace K hp).ord_mul hf hden
  rw [← (div_eq_iff hden).mp f.num_div_denom, hpoly f.num (RatFunc.num_ne_zero hf),
    hpoly f.denom f.denom_ne_zero] at hprod
  rw [Stacks.Chow.ordAt_eq_multiplicity_sub_multiplicity hp hpm]
  exact eq_sub_iff_add_eq.mpr hprod.symm

open Classical in
private noncomputable def placeOfPolynomial {K : Type*} [Field K] [DecidableEq (RatFunc K)]
    (p : K[X]) : Place K (RatFunc K) :=
  if h : p.Monic ∧ Irreducible p then finitePlace K h.2 else placeInfty K

private theorem placeOfPolynomial_of_monic_irreducible {K : Type*} [Field K]
    [DecidableEq (RatFunc K)] {p : K[X]} (hp : Irreducible p) (hpm : p.Monic) :
    placeOfPolynomial p = finitePlace K hp :=
  dite_eq_left (show p.Monic ∧ Irreducible p from ⟨hpm, hp⟩)

private theorem monicIrreducible_bijOn_finitePlaces (K : Type*) [Field K]
    [DecidableEq (RatFunc K)] :
    Set.BijOn (placeOfPolynomial (K := K)) {p | p.Monic ∧
      Irreducible p} {v | v ≠ placeInfty K} := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [Set.mem_ofPred_eq, placeOfPolynomial_of_monic_irreducible hp.2 hp.1]
    exact (placeInfty_ne_ofHeightOneSpectrum K _).symm
  · intro p hp q hq h
    rw [placeOfPolynomial_of_monic_irreducible hp.2 hp.1,
      placeOfPolynomial_of_monic_irreducible hq.2 hq.1] at h
    have hprime := Place.ofHeightOneSpectrum_injective (K := K) (F := RatFunc K) h
    have hspan : Ideal.span {p} = Ideal.span {q} :=
      congrArg HeightOneSpectrum.asIdeal hprime
    exact Polynomial.eq_of_monic_of_associated hp.1 hq.1
      (Ideal.span_singleton_eq_span_singleton.mp hspan)
  · intro v hv
    rcases eq_ofHeightOneSpectrum_or_eq_placeInfty v with ⟨w, rfl⟩ | h
    · obtain ⟨p, hp, hspan⟩ := exists_irreducible_span K w
      let q := normalize p
      have hqm : q.Monic := Polynomial.monic_normalize hp.ne_zero
      have hnormalize : Associated p q := associated_normalize p
      have hq : Irreducible q := hnormalize.irreducible hp
      refine ⟨q, ⟨hqm, hq⟩, ?_⟩
      rw [placeOfPolynomial_of_monic_irreducible hq hqm]
      apply congrArg (Place.ofHeightOneSpectrum (K := K) (F := RatFunc K))
      apply HeightOneSpectrum.ext
      exact (Ideal.span_singleton_eq_span_singleton.mpr hnormalize.symm).trans hspan.symm
    · exact (hv h).elim

/-- The orders of a nonzero rational function vanish off a finite set of places. -/
theorem finite_setOf_ord_ne_zero {K : Type*} [Field K] {f : RatFunc K} (hf : f ≠ 0) :
    {v : Place K (RatFunc K) | v.ord f ≠ 0}.Finite := by
  classical
  let coeff (p : K[X]) := Stacks.Chow.ordAt p f * (p.natDegree : ℤ)
  refine ((Set.finite_singleton (placeInfty K)).union
    ((Stacks.Chow.finite_support_ordAt f).image placeOfPolynomial)).subset ?_
  intro v hv
  rcases eq_or_ne v (placeInfty K) with h | h
  · exact Or.inl h
  obtain ⟨p, hpoly, hplace⟩ := (monicIrreducible_bijOn_finitePlaces K).surjOn h
  have hord : (finitePlace K hpoly.2).ord f ≠ 0 := by
    rw [← placeOfPolynomial_of_monic_irreducible hpoly.2 hpoly.1, hplace]
    exact hv
  refine Or.inr ⟨p, ?_, hplace⟩
  change coeff p ≠ 0
  rw [show coeff p = Stacks.Chow.ordAt p f * (p.natDegree : ℤ) from rfl,
    ← ord_finitePlace_eq_stacks hpoly.2 hpoly.1 hf]
  exact mul_ne_zero hord (Int.natCast_ne_zero.mpr hpoly.2.natDegree_pos.ne')

/-- A divisor of the order of a rational function has degree zero. -/
theorem degree_eq_zero_of_forall_eq_ord {K : Type*} [Field K] {f : RatFunc K}
    (D : Divisor K (RatFunc K)) (hD : ∀ v : Place K (RatFunc K), D v = v.ord f) :
    Divisor.degree D = 0 := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · have hz : D = 0 := Finsupp.ext fun v => (hD v).trans (v.ord_zero.trans rfl)
    rw [hz, map_zero]
  let T : Set K[X] := {p | p.Monic ∧ Irreducible p}
  let S : Set (Place K (RatFunc K)) := {v | v ≠ placeInfty K}
  let weight (v : Place K (RatFunc K)) := D v * (v.deg : ℤ)
  let coeff (p : K[X]) := Stacks.Chow.ordAt p f * (p.natDegree : ℤ)
  have hcoeff : (∑ᶠ p ∈ T, coeff p) = ∑ᶠ p, coeff p := by
    rw [← finsum_mem_univ coeff]
    refine finsum_mem_inter_support_eq' coeff T Set.univ fun p hp => ⟨fun _ => trivial, fun _ => ?_⟩
    by_contra h
    have hzero : Stacks.Chow.ordAt p f = 0 := by
      by_cases hm : p.Monic
      · exact Stacks.Chow.ordAt_eq_zero_of_not_irreducible (fun hi => h ⟨hm, hi⟩) f
      · exact Stacks.Chow.ordAt_eq_zero_of_not_monic hm f
    exact hp (by simp only [coeff, hzero, zero_mul])
  have hsum : (∑ᶠ v ∈ S, weight v) = ∑ᶠ p, coeff p := by
    rw [← hcoeff]
    symm
    refine finsum_mem_eq_of_bijOn placeOfPolynomial (monicIrreducible_bijOn_finitePlaces K)
      fun p hp => ?_
    simp only [weight, coeff, placeOfPolynomial_of_monic_irreducible hp.2 hp.1, hD,
      ord_finitePlace_eq_stacks hp.2 hp.1 hf, deg_finitePlace]
  have hsupport : Function.support weight ⊆ (D.support : Set (Place K (RatFunc K))) :=
    fun v hv => Finsupp.mem_support_iff.mpr fun hz => hv (by simp only [weight, hz, zero_mul])
  have htotal : Divisor.degree D = ∑ᶠ v, weight v := by
    rw [finsum_eq_sum_of_support_subset _ hsupport, Divisor.degree, Finsupp.liftAddHom_apply,
      Finsupp.sum]
    rfl
  have hall : insert (placeInfty K) S = Set.univ := by
    ext v
    exact ⟨fun _ => trivial, fun _ => (eq_or_ne v (placeInfty K)).imp id id⟩
  have hinfty := placeInfty_ne_ofHeightOneSpectrum K
  have hw : weight (placeInfty K) = Stacks.Chow.ordAtInfty f := by
    change D (placeInfty K) * ((placeInfty K).deg : ℤ) = _
    rw [hD, deg_eq_one_of_forall_ne_ofHeightOneSpectrum (placeInfty K) hinfty,
      Nat.cast_one, mul_one, ord_eq_neg_intDegree_of_forall_ne_ofHeightOneSpectrum
        (placeInfty K) hinfty hf, Stacks.Chow.ordAtInfty]
  rw [htotal, ← finsum_mem_univ weight, ← hall,
    finsum_mem_insert' _ (show placeInfty K ∉ S from fun h => h rfl)
      (((D.support.finite_toSet).subset hsupport).inter_of_right S),
    hw, hsum, add_comm]
  exact Stacks.Chow.finsum_ordAt_mul_natDegree_add_ordAtInfty_eq_zero f hf

/-- Specialize the rational-function product formula to a polynomial. -/
theorem degree_eq_zero_of_forall_eq_ord_algebraMap {K : Type*} [Field K] (q : Polynomial K) :
    ∀ D : Divisor K (RatFunc K),
      (∀ v : Place K (RatFunc K), D v = v.ord (algebraMap (Polynomial K) (RatFunc K) q)) →
        Divisor.degree D = 0 :=
  degree_eq_zero_of_forall_eq_ord

end AlgebraicCurve.RationalFunctionField

namespace AlgebraicCurves.Places.Rational.Proofs
namespace RationalFunctionField_degree_eq_zero_of_forall_eq_ord_algebraMap
namespace AlgebraicCurve.RationalFunctionField.WFj

open _root_.AlgebraicCurve _root_.AlgebraicCurve.RationalFunctionField IsDedekindDomain Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

theorem ne_finitePlace_of_forall_ne {v : Place K (RatFunc K)}
    (hv : ∀ w : HeightOneSpectrum K[X], v ≠ Place.ofHeightOneSpectrum w) {p : K[X]}
    (hp : Irreducible p) : v ≠ finitePlace K hp :=
  hv (heightOneSpectrumOfIrreducible K hp)

theorem single_add_single_apply_eq_ord {vinf : Place K (RatFunc K)}
    (hvinf : ∀ w : HeightOneSpectrum K[X], vinf ≠ Place.ofHeightOneSpectrum w)
    {p : K[X]} (hp : Irreducible p) (v : Place K (RatFunc K)) :
    (Finsupp.single (finitePlace K hp) (1 : ℤ)
        + Finsupp.single vinf (-(p.natDegree : ℤ))) v
      = v.ord (algebraMap K[X] (RatFunc K) p) := by
  classical
  have hinf : vinf = placeInfty K := by
    rcases eq_ofHeightOneSpectrum_or_eq_placeInfty vinf with ⟨w, hw⟩ | h
    · exact (hvinf w hw).elim
    · exact h
  rcases eq_ofHeightOneSpectrum_or_eq_placeInfty v with ⟨w, rfl⟩ | h
  · rw [add_apply, Finsupp.single_eq_of_ne (hvinf w).symm, add_zero]
    by_cases hw : w = heightOneSpectrumOfIrreducible K hp
    · subst w
      rw [show Place.ofHeightOneSpectrum (K := K) (F := RatFunc K)
          (heightOneSpectrumOfIrreducible K hp) = finitePlace K hp from rfl,
        Finsupp.single_eq_same]
      exact (ord_ofHeightOneSpectrum_of_span _ hp.ne_zero
        (heightOneSpectrumOfIrreducible_asIdeal K hp)).symm
    · have hv : Place.ofHeightOneSpectrum (K := K) (F := RatFunc K) w ≠ finitePlace K hp :=
        fun h => hw (Place.ofHeightOneSpectrum_injective (K := K) (F := RatFunc K) h)
      obtain ⟨q, hq, hspan⟩ := exists_irreducible_span K w
      have hndvd : ¬q ∣ p := fun hqp => hw (HeightOneSpectrum.ext
        (hspan.trans (Ideal.span_singleton_eq_span_singleton.mpr
          (hq.associated_of_dvd hp hqp))))
      rw [Finsupp.single_eq_of_ne hv,
        ord_ofHeightOneSpectrum_algebraMap_eq_multiplicity w hspan hp.ne_zero,
        multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]
  · rw [h.trans hinf.symm, add_apply, Finsupp.single_eq_of_ne
      (ne_finitePlace_of_forall_ne hvinf hp), zero_add, Finsupp.single_eq_same,
      ord_eq_neg_intDegree_of_forall_ne_ofHeightOneSpectrum vinf hvinf
        (RatFunc.algebraMap_ne_zero hp.ne_zero), RatFunc.intDegree_polynomial]

theorem degree_single_add_single {vinf : Place K (RatFunc K)}
    (hvinf : ∀ w : HeightOneSpectrum K[X], vinf ≠ Place.ofHeightOneSpectrum w)
    {p : K[X]} (hp : Irreducible p) :
    Divisor.degree (Finsupp.single (finitePlace K hp) (1 : ℤ)
        + Finsupp.single vinf (-(p.natDegree : ℤ))) = 0 :=
  degree_eq_zero_of_forall_eq_ord_algebraMap p _ (single_add_single_apply_eq_ord hvinf hp)

end AlgebraicCurve.RationalFunctionField.WFj
end RationalFunctionField_degree_eq_zero_of_forall_eq_ord_algebraMap
end AlgebraicCurves.Places.Rational.Proofs

open AlgebraicCurve in
open AlgebraicCurves.Places.Rational.Proofs in
open RationalFunctionField_degree_eq_zero_of_forall_eq_ord_algebraMap in
/-- The linear polynomial has a simple zero at its rational point and a simple pole at infinity. -/
theorem AlgebraicCurve.RationalFunctionField.ord_X_sub_C (K : Type*) [Field K]
    [DecidableEq (RatFunc K)] (b : K) (v : Place K (RatFunc K)) :
    v.ord (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C b)) =
      (Finsupp.single (placeOfPoint K b) (1 : ℤ) + Finsupp.single (placeInfty K) (-1 : ℤ)) v := by
  simpa only [placeOfPoint_def, Polynomial.natDegree_X_sub_C, Nat.cast_one] using
    (AlgebraicCurve.RationalFunctionField.WFj.single_add_single_apply_eq_ord
      (placeInfty_ne_ofHeightOneSpectrum K) (Polynomial.irreducible_X_sub_C b) v).symm
