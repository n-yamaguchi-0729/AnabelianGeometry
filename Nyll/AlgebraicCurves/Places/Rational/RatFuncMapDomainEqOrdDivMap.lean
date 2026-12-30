/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegreeEqZeroEqOrdAlgebraMap
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
import Nyll.SchemeTheory.RingTheory.Polynomial.MultisetLinearFactorNormalization

/-!
# Specialization on the rational line

Use a normalized linear equation for each geometric zero. Its reduction is
either monic of degree one or the constant one. The scalar left over after
multiplication is integral because the product has nonzero reduction.
Each point contributes a difference of two singletons to the divisor.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Rational.Proofs
namespace RationalFunctionField_mapDomain_eq_ord_div_map_of_primitive

open Polynomial AlgebraicCurve AlgebraicCurve.RationalFunctionField

namespace Ws14Port

theorem ValuationSubring.inv_mem_maximalIdeal_of_not_mem {L : Type*} [Field L]
    {A : ValuationSubring L} {β : L} (hβ : β ∉ A) :
    ∃ h : β⁻¹ ∈ A, (⟨β⁻¹, h⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
  have h := (A.mem_or_inv_mem β).resolve_left hβ
  refine ⟨h, (IsLocalRing.mem_maximalIdeal _).mpr ?_⟩
  rintro ⟨u, hu⟩
  apply hβ
  have e : (u.val : L) = β⁻¹ := congrArg Subtype.val hu
  have nz : β ≠ 0 := fun eq => hβ (eq.symm ▸ A.zero_mem)
  have e' : ((u⁻¹).val : L) = β := by
    apply mul_left_cancel₀ (inv_ne_zero nz)
    rw [inv_mul_cancel₀ nz, ← e]
    exact congrArg Subtype.val u.val_inv
  exact e' ▸ (u⁻¹).val.property

theorem mem_of_mem_roots_map_of_monic {L : Type*} [Field L] {A : ValuationSubring L}
    {P : Polynomial A} (hP : P.Monic) {r : L}
    (hr : r ∈ (P.map (algebraMap A L)).roots) : r ∈ A := by
  have hi : IsIntegral A r :=
    ⟨P, hP, by
      rw [Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots'.mp hr).2⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact a.property

private lemma mapLinearProduct {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : Multiset R) :
    Polynomial.map f (s.map fun x => X - C x).prod =
      ((s.map f).map fun y => X - C y).prod := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.map_one]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, ih]

theorem exists_multiset_map_monic_eq_prod {L : Type*} [Field L] [IsAlgClosed L]
    {A : ValuationSubring L} {P : Polynomial A} (hP : P.Monic) :
    ∃ s : Multiset A, s.map (algebraMap A L) = (P.map (algebraMap A L)).roots ∧
      P = (s.map fun t => Polynomial.X - Polynomial.C t).prod := by
  let f := algebraMap A L
  let R := (P.map f).roots
  let t := R.attach.map (fun a => (⟨a.val, mem_of_mem_roots_map_of_monic hP a.property⟩ : A))
  have ht : t.map f = R := by
    unfold t
    rw [Multiset.map_map]
    exact Multiset.attach_map_val R
  refine ⟨t, ht, Polynomial.map_injective f (IsFractionRing.injective A L) ?_⟩
  rw [mapLinearProduct, ht]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hP.map f)
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm).symm

private theorem congruentOne {R S : Type*} [CommRing R] [IsLocalRing R] [Field S]
    (f : R →+* S) (hf : ∀ x ∈ IsLocalRing.maximalIdeal R, f x = 0) {p : R[X]}
    (h : ∀ i, p.coeff i - (if i = 0 then 1 else 0) ∈ IsLocalRing.maximalIdeal R) :
    p.map f = 1 := by
  rw [← Polynomial.map_one f]
  ext i
  rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub, coeff_one]
  exact hf _ (h i)

theorem map_red_eq_of_factorisation {L : Type*} [Field L] {A : ValuationSubring L} {k : Type*}
  [Field k]
    (red : A →+* k) (hred : ∀ a : A, a ∈ IsLocalRing.maximalIdeal A → red a = 0)
    {P Pint Pout : Polynomial A} {c : A} (hfac : P = Polynomial.C c * Pint * Pout)
    (hPout : ∀ i : ℕ, Pout.coeff i - (if i = 0 then 1 else 0) ∈ IsLocalRing.maximalIdeal A) :
    P.map red = Polynomial.C (red c) * Pint.map red := by
  rw [hfac, Polynomial.map_mul, congruentOne red hred hPout, mul_one, Polynomial.map_mul,
    Polynomial.map_C]

theorem red_ne_zero_of_not_mem {L : Type*} [Field L] {A : ValuationSubring L} {k : Type*} [Field k]
    (red : A →+* k) {c : A} (hc : c ∉ IsLocalRing.maximalIdeal A) : red c ≠ 0 := by
  exact ((not_not.mp (mt (IsLocalRing.mem_maximalIdeal c).mpr hc)).map red).ne_zero

section Normalization

variable {L : Type*} [Field L] (A : ValuationSubring L)

private theorem normalized (s : Multiset L) :
    ∃ (d : L) (M N : A[X]), M.Monic ∧ N.map (IsLocalRing.residue A) = 1 ∧
      (s.map fun a => X - C a).prod = C d * (M * N).map (algebraMap A L) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨1, 1, 1, monic_one, Polynomial.map_one _, ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, C_1, mul_one, Polynomial.map_one]
  | cons a s ih =>
    obtain ⟨d, M, N, hM, hN, e⟩ := ih
    rw [Multiset.map_cons, Multiset.prod_cons, e]
    by_cases ha : a ∈ A
    · let x : A := ⟨a, ha⟩
      refine ⟨d, (X - C x) * M, N, (monic_X_sub_C x).mul hM, hN, ?_⟩
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        show algebraMap A L x = a from rfl]
      ring
    obtain ⟨h, hm⟩ := ValuationSubring.inv_mem_maximalIdeal_of_not_mem ha
    let b : A := ⟨a⁻¹, h⟩
    have hb : IsLocalRing.residue A b = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hm
    refine ⟨(-a) * d, M, (1 - C b * X) * N, hM, ?_, ?_⟩
    · rw [Polynomial.map_mul, hN, mul_one, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_mul, Polynomial.map_C, hb, C_0, zero_mul, sub_zero]
    have nz : a ≠ 0 := fun eq => ha (eq.symm ▸ A.zero_mem)
    have lin : X - C a = C (-a) * (1 - C a⁻¹ * X) := by
      have h := prod_X_sub_C_eq_C_mul_prod_one_sub (a ::ₘ 0)
        (by
          intro r hr
          rcases Multiset.mem_cons.mp hr with rfl | hr
          · exact nz
          · exact (Multiset.notMem_zero _ hr).elim)
      simpa only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
        mul_one] using h
    simp only [lin, C_mul, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_C,
      Polynomial.map_X, show algebraMap A L b = a⁻¹ from rfl]
    ring

private theorem vanishes (P : A[X]) :
    P.map (IsLocalRing.residue A) = 0 ↔ ∀ i, P.coeff i ∈ IsLocalRing.maximalIdeal A := by
  constructor
  · intro h i
    rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_map, h, coeff_zero]
  · intro h
    ext i
    rw [coeff_map, coeff_zero, IsLocalRing.residue_eq_zero_iff]
    exact h i

private theorem integralMultiplier {P B : A[X]} (h : B.map (IsLocalRing.residue A) ≠ 0)
    {z : L} (eq : P.map (algebraMap A L) = C z * B.map (algebraMap A L)) : z ∈ A := by
  by_contra hz
  obtain ⟨hmem, hmax⟩ := ValuationSubring.inv_mem_maximalIdeal_of_not_mem hz
  let a : A := ⟨z⁻¹, hmem⟩
  have nz : z ≠ 0 := fun e => hz (e.symm ▸ A.zero_mem)
  have e : B = C a * P := by
    apply Polynomial.map_injective (algebraMap A L) (IsFractionRing.injective A L)
    rw [Polynomial.map_mul, Polynomial.map_C, eq, ← mul_assoc, ← C_mul,
      show algebraMap A L a = z⁻¹ from rfl, inv_mul_cancel₀ nz, C_1, one_mul]
  apply h
  rw [e, Polynomial.map_mul, Polynomial.map_C, (IsLocalRing.residue_eq_zero_iff a).mpr hmax,
    C_0, zero_mul]

end Normalization

theorem exists_eq_C_mul_monic_mul_of_valuationSubring
    {L : Type*} [Field L] [IsAlgClosed L] {A : ValuationSubring L}
    (P : Polynomial A) :
    ∃ (c : A) (Pint Pout : Polynomial A),
      P = Polynomial.C c * Pint * Pout ∧
      Pint.Monic ∧
      (∀ i : ℕ, Pout.coeff i - (if i = 0 then 1 else 0) ∈ IsLocalRing.maximalIdeal A) ∧
      (∀ β ∈ (Pout.map (algebraMap A L)).roots, β ∉ A) ∧
      (c ∈ IsLocalRing.maximalIdeal A ↔ ∀ i, P.coeff i ∈ IsLocalRing.maximalIdeal A) := by
  let f := algebraMap A L
  let ρ := IsLocalRing.residue A
  obtain ⟨d, M, N, hM, hN, eq⟩ := normalized A (P.map f).roots
  have nz : (M * N).map ρ ≠ 0 := by
    rw [Polynomial.map_mul, hN, mul_one]
    exact (hM.map ρ).ne_zero
  let z := (P.map f).leadingCoeff * d
  have fac : P.map f = C z * (M * N).map f := by
    conv_lhs => rw [(IsAlgClosed.splits (P.map f)).eq_prod_roots, eq]
    rw [← mul_assoc, ← C_mul]
  let c : A := ⟨z, integralMultiplier A nz fac⟩
  have e : P = C c * M * N := by
    apply Polynomial.map_injective f (IsFractionRing.injective A L)
    rw [mul_assoc, Polynomial.map_mul, Polynomial.map_C]
    exact fac
  refine ⟨c, M, N, e, hM, ?_, ?_, ?_⟩
  · intro i
    rw [← coeff_one, ← IsLocalRing.residue_eq_zero_iff, map_sub, ← coeff_map, ← coeff_map,
      hN, Polynomial.map_one, sub_self]
  · intro y hy mem
    let a : A := ⟨y, mem⟩
    have ha : f (N.eval a) = 0 := (eval_map_apply f (p := N) a).symm.trans (mem_roots'.mp hy).2
    have hzero : N.eval a = 0 := (map_eq_zero_iff f (IsFractionRing.injective A L)).mp ha
    have bad := eval_map_apply ρ (p := N) a
    rw [hN, eval_one, hzero, map_zero] at bad
    exact one_ne_zero bad
  · rw [← vanishes A, e, mul_assoc, Polynomial.map_mul, Polynomial.map_C,
      mul_eq_zero, or_iff_left nz, C_eq_zero, IsLocalRing.residue_eq_zero_iff]

section MsDiv

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

/-- Sum of the point divisors minus the corresponding copies of infinity. -/
noncomputable def msDiv (t : Multiset K) : Divisor K (RatFunc K) :=
  (t.map fun a => Finsupp.single (placeOfPoint K a) (1 : ℤ) -
    Finsupp.single (placeInfty K) (1 : ℤ)).sum

variable {K}

theorem msDiv_add (s t : Multiset K) : msDiv K (s + t) = msDiv K s + msDiv K t := by
  simp only [msDiv, Multiset.map_add, Multiset.sum_add]

private theorem msDiv_cons (a : K) (s : Multiset K) :
    msDiv K (a ::ₘ s) = (Finsupp.single (placeOfPoint K a) (1 : ℤ) -
      Finsupp.single (placeInfty K) (1 : ℤ)) + msDiv K s := by
  simp only [msDiv, Multiset.map_cons, Multiset.sum_cons]

theorem ord_X_sub_C_eq (w : Place K (RatFunc K)) (a : K) :
    w.ord (algebraMap K[X] (RatFunc K) (X - C a))
      = (Finsupp.single (placeOfPoint K a) (1 : ℤ) - Finsupp.single (placeInfty K) (1 : ℤ)) w := by
  simpa only [sub_eq_add_neg, Finsupp.single_neg] using ord_X_sub_C K a w

omit [DecidableEq (RatFunc K)] in
theorem prod_X_sub_C_ne_zero (s : Multiset K) :
    (s.map fun a => X - C a).prod ≠ 0 :=
  (monic_multisetProd_X_sub_C s).ne_zero

theorem ord_prod_X_sub_C_eq (w : Place K (RatFunc K)) (s : Multiset K) :
    w.ord (algebraMap K[X] (RatFunc K) (s.map fun a => X - C a).prod) = msDiv K s w := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [msDiv, Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero,
      _root_.map_one, w.ord_one, zero_apply]
  | cons a s ih =>
    rw [msDiv_cons, add_apply, ← ord_X_sub_C_eq, ← ih, Multiset.map_cons,
      Multiset.prod_cons, map_mul]
    exact w.ord_mul (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a))
      (RatFunc.algebraMap_ne_zero (prod_X_sub_C_ne_zero s))

omit [DecidableEq (RatFunc K)] in
theorem ord_C_mul_eq {c : K} (hc : c ≠ 0) {R : K[X]} (w : Place K (RatFunc K)) :
    w.ord (algebraMap K[X] (RatFunc K) (C c * R)) = w.ord (algebraMap K[X] (RatFunc K) R) := by
  rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← Algebra.smul_def]
  exact w.ord_smul_of_ne_zero hc _

theorem ord_algebraMap_eq_msDiv_roots {R : K[X]} (hR : R ≠ 0) (hsplit : R.Splits)
    (w : Place K (RatFunc K)) :
    w.ord (algebraMap K[X] (RatFunc K) R) = msDiv K R.roots w := by
  conv_lhs => rw [hsplit.eq_prod_roots]
  rw [ord_C_mul_eq (leadingCoeff_ne_zero.mpr hR)]
  exact ord_prod_X_sub_C_eq w _

omit [DecidableEq (RatFunc K)] in
theorem ord_div_eq {F : Type*} [Field F] [Algebra K F] (w : Place K F) {f g : F} (hf : f ≠ 0)
    (hg : g ≠ 0) : w.ord (f / g) = w.ord f - w.ord g := by
  symm
  apply sub_eq_iff_eq_add.mpr
  have eq := w.ord_mul (div_ne_zero hf hg) hg
  rw [div_mul_cancel₀ _ hg] at eq
  exact eq

private theorem push_cons {k : Type*} [Field k]
    (g : Place K (RatFunc K) → Place k (RatFunc k)) (a : K) (s : Multiset K) :
    Finsupp.mapDomain g (msDiv K (a ::ₘ s)) =
      (Finsupp.single (g (placeOfPoint K a)) (1 : ℤ) -
        Finsupp.single (g (placeInfty K)) (1 : ℤ)) + Finsupp.mapDomain g (msDiv K s) := by
  rw [msDiv_cons, Finsupp.mapDomain_add, ← Finsupp.mapDomain.addMonoidHom_apply,
    map_sub, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]

theorem mapDomain_msDiv {k : Type*} [Field k]
    (g : Place K (RatFunc K) → Place k (RatFunc k)) (t : Multiset K) :
    Finsupp.mapDomain g (msDiv K t)
      = (t.map fun a => Finsupp.single (g (placeOfPoint K a)) (1 : ℤ)).sum
          - (Multiset.card t : ℤ) • Finsupp.single (g (placeInfty K)) (1 : ℤ) := by
  induction t using Multiset.induction_on with
  | empty =>
    simp only [msDiv, Multiset.map_zero, Multiset.sum_zero, Finsupp.mapDomain_zero,
      Multiset.card_zero, Nat.cast_zero, zero_smul, sub_zero]
  | cons a s ih =>
    rw [push_cons, ih, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel

end MsDiv

private theorem pushSeparated {L k : Type*} [Field L] [Field k] [DecidableEq (RatFunc L)]
    [DecidableEq (RatFunc k)] {A : ValuationSubring L} (red : A →+* k)
    (sp : Place L (RatFunc L) → Place k (RatFunc k))
    (hsp_int : ∀ a : A, sp (placeOfPoint L (a : L)) = placeOfPoint k (red a))
    (hsp_out : ∀ a : L, a ∉ A → sp (placeOfPoint L a) = placeInfty k)
    (hsp_infty : sp (placeInfty L) = placeInfty k)
    (t : Multiset A) (s : Multiset L) (hs : ∀ x ∈ s, x ∉ A) :
    Finsupp.mapDomain sp (msDiv L (t.map (algebraMap A L) + s)) = msDiv k (t.map red) := by
  have away : Finsupp.mapDomain sp (msDiv L s) = 0 := by
    induction s using Multiset.induction_on with
    | empty => rw [msDiv, Multiset.map_zero, Multiset.sum_zero, Finsupp.mapDomain_zero]
    | cons a s ih =>
      rw [push_cons, hsp_out a (hs a (Multiset.mem_cons_self a s)), hsp_infty, sub_self,
        zero_add]
      exact ih fun b hb => hs _ (Multiset.mem_cons_of_mem hb)
  rw [msDiv_add, Finsupp.mapDomain_add, away, add_zero]
  induction t using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, msDiv, Multiset.sum_zero, Finsupp.mapDomain_zero]
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.map_cons, push_cons, hsp_infty, ih, msDiv_cons,
      show algebraMap A L a = (a : L) from rfl, hsp_int]

theorem primitive_push_and_reduce
    {L : Type*} [Field L] [IsAlgClosed L] [DecidableEq (RatFunc L)] {A : ValuationSubring L}
    {k : Type*} [Field k] [DecidableEq (RatFunc k)] (red : A →+* k)
    (hred : ∀ a : A, a ∈ IsLocalRing.maximalIdeal A → red a = 0)
    (sp : Place L (RatFunc L) → Place k (RatFunc k))
    (hsp_int : ∀ a : A, sp (placeOfPoint L (a : L)) = placeOfPoint k (red a))
    (hsp_out : ∀ a : L, a ∉ A → sp (placeOfPoint L a) = placeInfty k)
    (hsp_infty : sp (placeInfty L) = placeInfty k)
    (P : Polynomial A) (hP : ∃ i, P.coeff i ∉ IsLocalRing.maximalIdeal A) :
    ∃ t : Multiset A,
      P.map (algebraMap A L) ≠ 0 ∧ P.map red ≠ 0 ∧
      Finsupp.mapDomain sp (msDiv L (P.map (algebraMap A L)).roots) = msDiv k (t.map red) ∧
      ∀ v' : Place k (RatFunc k),
        v'.ord (algebraMap k[X] (RatFunc k) (P.map red)) = msDiv k (t.map red) v' := by
  obtain ⟨a, M, N, eq, mon, one, out, hc⟩ := exists_eq_C_mul_monic_mul_of_valuationSubring P
  obtain ⟨i, hi⟩ := hP
  have hu : a ∉ IsLocalRing.maximalIdeal A := fun h => hi (hc.mp h i)
  have h0 : P ≠ 0 := by
    intro h
    apply hi
    rw [h, coeff_zero]
    exact Ideal.zero_mem _
  let f := algebraMap A L
  have nz : P.map f ≠ 0 := (Polynomial.map_ne_zero_iff (IsFractionRing.injective A L)).mpr h0
  have r := map_red_eq_of_factorisation red hred eq one
  have ra := red_ne_zero_of_not_mem red hu
  obtain ⟨t, ht, prod⟩ := exists_multiset_map_monic_eq_prod mon
  refine ⟨t, nz, ?_, ?_, ?_⟩
  · rw [r]
    exact mul_ne_zero (C_ne_zero.mpr ra) (mon.map red).ne_zero
  · have h : P.map f = C (f a) * (M.map f * N.map f) := by
      rw [eq, mul_assoc, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul]
    rw [h] at nz
    have hfa : f a ≠ 0 := fun hz => nz (by rw [hz, C_0, zero_mul])
    have hp : M.map f * N.map f ≠ 0 := fun hz => nz (by rw [hz, mul_zero])
    rw [h, roots_C_mul _ hfa, roots_mul hp, ← ht]
    exact pushSeparated red sp hsp_int hsp_out hsp_infty t _ out
  · intro v
    rw [r, ord_C_mul_eq ra, prod, mapLinearProduct]
    exact ord_prod_X_sub_C_eq _ _

end Ws14Port

open Ws14Port in
theorem _root_.AlgebraicCurve.RationalFunctionField.mapDomain_eq_ord_div_map_of_primitive
    {L : Type*} [Field L] [IsAlgClosed L] [DecidableEq (RatFunc L)] {A : ValuationSubring L}
    {k : Type*} [Field k] [DecidableEq (RatFunc k)] (red : A →+* k)
    (hred : ∀ a : A, a ∈ IsLocalRing.maximalIdeal A → red a = 0)
    (sp : Place L (RatFunc L) → Place k (RatFunc k))
    (hsp_int : ∀ a : A, sp (placeOfPoint L (a : L)) = placeOfPoint k (red a))
    (hsp_out : ∀ a : L, a ∉ A → sp (placeOfPoint L a) = placeInfty k)
    (hsp_infty : sp (placeInfty L) = placeInfty k)
    (P Q : Polynomial A) (hP : ∃ i, P.coeff i ∉ IsLocalRing.maximalIdeal A)
    (hQ : ∃ i, Q.coeff i ∉ IsLocalRing.maximalIdeal A)
    (D : Divisor L (RatFunc L))
    (hD : ∀ w, D w = w.ord (algebraMap (Polynomial L) (RatFunc L) (P.map (algebraMap A L))
                              / algebraMap (Polynomial L) (RatFunc L) (Q.map (algebraMap A L)))) :
    ∀ v' : Place k (RatFunc k),
      Finsupp.mapDomain sp D v'
        = v'.ord (algebraMap (Polynomial k) (RatFunc k) (P.map red)
                  / algebraMap (Polynomial k) (RatFunc k) (Q.map red)) := by
  let R (p : A[X]) := msDiv L (p.map (algebraMap A L)).roots
  have specialize (p : A[X]) (hp : ∃ i, p.coeff i ∉ IsLocalRing.maximalIdeal A) :
      p.map (algebraMap A L) ≠ 0 ∧ p.map red ≠ 0 ∧
        ∀ v, Finsupp.mapDomain sp (R p) v =
          Place.ord v (algebraMap k[X] (RatFunc k) (p.map red)) := by
    obtain ⟨_, hl, hk, map, val⟩ := primitive_push_and_reduce red hred sp hsp_int hsp_out
      hsp_infty p hp
    exact ⟨hl, hk, fun v => (DFunLike.congr_fun map v).trans (val v).symm⟩
  obtain ⟨pL, pk, ep⟩ := specialize P hP
  obtain ⟨qL, qk, eq⟩ := specialize Q hQ
  have e : D = R P - R Q := by
    ext w
    rw [hD, ord_div_eq w (RatFunc.algebraMap_ne_zero pL) (RatFunc.algebraMap_ne_zero qL),
      sub_apply]
    exact congrArg₂ (· - ·) (ord_algebraMap_eq_msDiv_roots pL (IsAlgClosed.splits _) w)
      (ord_algebraMap_eq_msDiv_roots qL (IsAlgClosed.splits _) w)
  intro v
  rw [e, ← Finsupp.mapDomain.addMonoidHom_apply, map_sub, sub_apply,
    Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain.addMonoidHom_apply, ep, eq]
  exact (ord_div_eq v (RatFunc.algebraMap_ne_zero pk) (RatFunc.algebraMap_ne_zero qk)).symm

end RationalFunctionField_mapDomain_eq_ord_div_map_of_primitive
end AlgebraicCurves.Places.Rational.Proofs
end ProofImplementation
