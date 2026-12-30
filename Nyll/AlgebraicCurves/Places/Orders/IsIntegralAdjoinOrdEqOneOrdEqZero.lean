/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR

import Mathlib.RingTheory.DedekindDomain.Factorization
import StacksFrontier.NumberTheory.Adeles.GlobalFunctionField.DedekindPlaces
import StacksFrontier.RingTheory.IntegralClosure.DedekindDomain

/-!
# An integral function with one prescribed simple zero

Let J be the product of the marked prime ideals and p the selected one.
Choose a generator for p modulo pJ. It cannot lie in p², nor in any other
marked prime. This gives the exact orders without choosing local parameters.
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_exists_isIntegral_adjoin_and_ord_eq_one_and_forall_ord_eq_zero

open _root_.AlgebraicCurve
open _root_.IsDedekindDomain

open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace Place
open _root_.AlgebraicCurve.Place
namespace MovingLemma
open _root_.AlgebraicCurve.Place
open _root_.AlgebraicCurve

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem adicValuation_eq_valuation {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R F]
    [IsFractionRing R F] (v : Place k F) (w : HeightOneSpectrum R)
    (h : v.toValuationSubring = (w.valuation F).valuationSubring) (f : F) :
    v.adicValuation f = w.valuation F f := by
  have equal := Valuation.eq_of_valuationSubring_eq_of_surjective
    (v.adicValuation_valuationSubring.trans h) (v.heightOneSpectrum.valuation_surjective F)
    (w.valuation_surjective F)
  rw [equal]

scoped instance instIsPrincipalIdealRingAdjoinSingleton (x : F) :
    IsPrincipalIdealRing (Algebra.adjoin k ({x} : Set F)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact IsPrincipalIdealRing.of_surjective (Polynomial.aeval x (R := k)).rangeRestrict
    (AlgHom.rangeRestrict_surjective _)

variable (k) in
/-- The normalization of the polynomial chart determined by x. -/
abbrev holRing (x : F) : Subalgebra (Algebra.adjoin k ({x} : Set F)) F :=
  integralClosure (Algebra.adjoin k ({x} : Set F)) F

section Dedekind

variable (x : F) [FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F]
  [Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set F)) F]

scoped instance instIsDedekindDomainHolRing : IsDedekindDomain (holRing k x) :=
  (IsIntegralClosure.isDedekindDomain_and_comap_surjective_and_quasiFinite
    (Algebra.adjoin k ({x} : Set F)) (IntermediateField.adjoin k ({x} : Set F)) F
    (holRing k x)).1

scoped instance instIsFractionRingHolRing : IsFractionRing (holRing k x) F :=
  IsIntegralClosure.isFractionRing_of_finite_extension (Algebra.adjoin k ({x} : Set F))
    (IntermediateField.adjoin k ({x} : Set F)) F (holRing k x)

end Dedekind

theorem forall_mem_of_mem (x : F) (w : Place k F) (hx : x ∈ w.toValuationSubring)
    (a : holRing k x) : algebraMap (holRing k x) F a ∈ w.toValuationSubring := by
  exact w.mem_toValuationSubring_of_isIntegral_adjoin hx a.property

private theorem selectGenerator {R ι : Type*} [CommRing R] [IsDedekindDomain R] [Finite ι]
    (prime : ι → HeightOneSpectrum R) (injective : Function.Injective prime) (i : ι) :
    ∃ y : R, y ∈ (prime i).asIdeal ∧ y ∉ (prime i).asIdeal ^ 2 ∧
      ∀ j, j ≠ i → y ∉ (prime j).asIdeal := by
  classical
  let := Fintype.ofFinite ι
  let p := (prime i).asIdeal
  let J := ∏ j, (prime j).asIdeal
  have below (j : ι) : J ≤ (prime j).asIdeal :=
    Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ j))
  have nz : p * J ≠ 0 := mul_ne_zero (prime i).ne_bot
    (Finset.prod_ne_zero_iff.mpr fun j _ => (prime j).ne_bot)
  obtain ⟨y, gen⟩ := IsDedekindDomain.exists_sup_span_eq
    (show p * J ≤ p from Ideal.mul_le_left) nz
  have force (I : Ideal R) (lo : p * J ≤ I) (hy : y ∈ I) : p ≤ I := by
    exact gen.ge.trans (sup_le lo ((Ideal.span_singleton_le_iff_mem _).mpr hy))
  have inside : y ∈ p :=
    (show Ideal.span {y} ≤ p from le_sup_right.trans gen.le) (Ideal.mem_span_singleton_self _)
  refine ⟨y, inside, fun square => ?_, fun j ne hj => ?_⟩
  · have strict : p ^ 2 < p ^ 1 :=
      Ideal.pow_right_strictAnti p (prime i).ne_bot (prime i).isPrime.ne_top (by decide)
    rw [pow_one] at strict
    apply strict.not_ge
    exact force _ (by rw [pow_two]; exact Ideal.mul_mono_right (below i)) square
  · have le := force _ (Ideal.mul_le_right.trans (below j)) hj
    exact ne (injective (HeightOneSpectrum.ext
      ((prime i).isMaximal.eq_of_le (prime j).isPrime.ne_top le).symm))

theorem exists_isIntegral_and_ord_eq_one_and_forall_ord_eq_zero
    (x : F) (_hx : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set F)) F]
    (S : Finset (Place k F)) (P : Place k F) (hP : P ∈ S)
    (hS : ∀ Q ∈ S, x ∈ Q.toValuationSubring) :
    ∃ y : F, IsIntegral (Algebra.adjoin k ({x} : Set F)) y ∧ P.ord y = 1 ∧
      ∀ Q ∈ S, Q ≠ P → Q.ord y = 0 := by
  classical
  let R := holRing k x
  have inside (i : S) := forall_mem_of_mem x i.val (hS i.val i.property)
  let prime (i : S) := Place.centerHeightOneSpectrum R i.val (inside i)
  have chart (i : S) : i.val.toValuationSubring = (prime i).valuationSubringAtPrime F :=
    i.val.toValuationSubring_eq_of_forall_mem (inside i)
  have inj : Function.Injective prime := by
    intro i j eq
    apply Subtype.ext
    apply Place.ext
    rw [chart i, chart j, eq]
  let p : S := ⟨P, hP⟩
  obtain ⟨y, mem, square, away⟩ := selectGenerator prime inj p
  let f := algebraMap R F y
  have nz : f ≠ 0 := fun h => square (by
    have he : y = 0 := Subtype.ext h
    rw [he]
    exact Ideal.zero_mem _)
  have formula (i : S) : i.val.adicValuation f = (prime i).intValuation y := by
    have eq : i.val.toValuationSubring = ((prime i).valuation F).valuationSubring := by
      rw [chart i, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    rw [adicValuation_eq_valuation i.val (prime i) eq f]
    change (prime i).valuation F (algebraMap R F y) = _
    rw [HeightOneSpectrum.valuation_of_algebraMap]
  have criterion (i : S) (n : ℕ) :
      (n : ℤ) ≤ i.val.ord f ↔ y ∈ (prime i).asIdeal ^ n := by
    rw [← (prime i).intValuation_le_pow_iff_mem y n, ← formula i,
      i.val.adicValuation_eq_exp_neg_ord nz, WithZero.exp_le_exp, neg_le_neg_iff]
  refine ⟨f, y.property, ?_, ?_⟩
  · have lo := (criterion p 1).mpr (by rw [pow_one]; exact mem)
    have hi := mt (criterion p 2).mp square
    change p.val.ord f = 1
    omega
  · intro Q hQ ne
    let q : S := ⟨Q, hQ⟩
    have lo := (criterion q 0).mpr (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
    have hi : ¬(↑(1 : ℕ) : ℤ) ≤ q.val.ord f := by
      intro h
      have bad := (criterion q 1).mp h
      rw [pow_one] at bad
      exact away q (fun h => ne (congrArg Subtype.val h)) bad
    change q.val.ord f = 0
    omega

end AlgebraicCurve.Place.MovingLemma

end

theorem _root_.AlgebraicCurve.Place.exists_isIntegral_adjoin_and_ord_eq_one_and_forall_ord_eq_zero
    {k F : Type*} [Field k] [Field F] [Algebra k F] (x : F) (hx : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set F)) F]
    (S : Finset (Place k F)) (P : Place k F) (hP : P ∈ S)
    (hS : ∀ Q ∈ S, x ∈ Q.toValuationSubring) :
    ∃ y : F, IsIntegral (Algebra.adjoin k ({x} : Set F)) y ∧ P.ord y = 1 ∧
      ∀ Q ∈ S, Q ≠ P → Q.ord y = 0 :=
  AlgebraicCurve.Place.MovingLemma.exists_isIntegral_and_ord_eq_one_and_forall_ord_eq_zero
    x hx S P hP hS
end Place_exists_isIntegral_adjoin_and_ord_eq_one_and_forall_ord_eq_zero
end AlgebraicCurves.Places.Proofs
end ProofImplementation

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
