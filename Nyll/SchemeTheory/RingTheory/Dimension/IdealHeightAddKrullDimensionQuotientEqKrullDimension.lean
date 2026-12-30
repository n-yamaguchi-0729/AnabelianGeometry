/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Tactic.NormNum
import StacksFrontier.Order.HeightCoheight
import StacksFrontier.RingTheory.Etale.Height
import StacksFrontier.RingTheory.KrullDimension.FiniteTypeNeTop
import StacksFrontier.RingTheory.KrullDimension.IntegralExtension
import StacksFrontier.RingTheory.Equidimensional.FlatLocal
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

/-!
# Heights and dimensions of finite type algebras
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType

universe u v

namespace P2mDimFormula

open Ideal

theorem height_le_height_under_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (P : Ideal S) [P.IsPrime] :
    P.height ≤ (P.under R).height := by
  let p : PrimeSpectrum S := ⟨P, inferInstance⟩
  let f := PrimeSpectrum.comap (algebraMap R S)
  have hstrict : StrictMono f := fun _ _ hab => Ideal.IsIntegral.under_lt_under hab
  change p.asIdeal.height ≤ (f p).asIdeal.height
  simpa only [← PrimeSpectrum.height_eq_orderHeight] using
    Order.height_le_height_apply_of_strictMono f hstrict p

theorem height_eq_height_under_of_hasGoingDown {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R S] [Algebra.IsIntegral R S]
      [Algebra.HasGoingDown R S]
    (P : Ideal S) [P.IsPrime] : P.height = (P.under R).height :=
  le_antisymm (height_le_height_under_of_isIntegral P)
    (Ideal.height_le_height_of_liesOver_of_hasGoingDown (P.under R) P)

theorem ringKrullDim_mvPolynomial_fin (k : Type u) [Field k] (s : ℕ) :
    ringKrullDim (MvPolynomial (Fin s) k) = s := by
  simpa only [ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] using
    (MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite (R := k) (ι := Fin s))

theorem height_eq_ringKrullDim_of_isMaximal (k : Type u) {A : Type v} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A :=
  ((Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim k A).1 m).symm

theorem height_eq_of_isMaximal_mvPolynomial (k : Type u) [Field k] :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)), M.IsMaximal → M.height = n := by
  intro n M hM
  let : M.IsMaximal := hM
  have h := height_eq_ringKrullDim_of_isMaximal k M
  rw [ringKrullDim_mvPolynomial_fin] at h
  exact WithBot.coe_injective (h.trans (WithBot.coe_natCast n).symm)

theorem ringKrullDim_quotient_radical {A : Type v} [CommRing A] (I : Ideal A) :
    ringKrullDim (A ⧸ I.radical) = ringKrullDim (A ⧸ I) :=
  Order.krullDim_eq_of_orderIso
    (I.radical.primeSpectrumQuotientOrderIsoZeroLocus.trans
      ((Set.orderIsoOfEq _ _ (PrimeSpectrum.zeroLocus_radical I)).trans
        I.primeSpectrumQuotientOrderIsoZeroLocus.symm))

theorem ringKrullDim_quotient_radical_span_add_one (k : Type u) {A : Type v} [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal]
    {f : A} (hf : f ≠ 0) (hfm : f ∈ m) :
    ringKrullDim (A ⧸ (Ideal.span {f}).radical) + 1 = ringKrullDim A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  rw [ringKrullDim_quotient_radical]
  exact le_antisymm
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf))
    ((height_eq_ringKrullDim_of_isMaximal k m).symm.le.trans
      (Ideal.height_le_ringKrullDim_quotient_add_one hfm))

theorem exists_ringKrullDim_eq_natCast (k : Type u) (A : Type v) [Field k] [CommRing A]
    [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] : ∃ n : ℕ, ringKrullDim A = n := by
  have hbot : ringKrullDim A ≠ ⊥ := ne_of_gt
    ((WithBot.bot_lt_coe (0 : ℕ∞)).trans_le (ringKrullDim_nonneg_of_nontrivial (R := A)))
  let d := (ringKrullDim A).unbot hbot
  have hd : (d : WithBot ℕ∞) = ringKrullDim A := WithBot.coe_unbot _ hbot
  have htop : d ≠ ⊤ := fun h => ringKrullDim_ne_top_of_finiteType (κ := k)
    (hd.symm.trans (congrArg (fun a : ℕ∞ => (a : WithBot ℕ∞)) h))
  exact ⟨d.toNat, hd.symm.trans
    (congrArg (fun a : ℕ∞ => (a : WithBot ℕ∞)) (ENat.natCast_toNat htop).symm)⟩

theorem height_add_ringKrullDim_quotient_le {A : Type v} [CommRing A] (P : Ideal A) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) ≤ ringKrullDim A := by
  let p : PrimeSpectrum A := ⟨P, inferInstance⟩
  change (p.asIdeal.height : WithBot ℕ∞) + ringKrullDim (A ⧸ p.asIdeal) ≤ ringKrullDim A
  simpa only [← PrimeSpectrum.height_eq_orderHeight, coheight_eq_ringKrullDim_quotient,
    ringKrullDim] using Order.height_add_coheight_le_krullDim p

end P2mDimFormula

open P2mDimFormula in
/-- Integral extension of domains over an integrally closed base preserves prime height. -/
theorem _root_.Ideal.height_eq_height_under_of_isIntegrallyClosed_of_isIntegral
    (P B : Type u) [CommRing P] [IsDomain P] [IsNoetherianRing P] [IsIntegrallyClosed P]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [Algebra P B] [FaithfulSMul P B]
    [Algebra.IsIntegral P B] (q : Ideal B) [q.IsPrime] :
    q.height = (q.under P).height :=
  height_eq_height_under_of_hasGoingDown q

open P2mDimFormula in
/-- Integral extension of finite type domains over a field preserves prime height. -/
theorem _root_.Ideal.height_eq_height_under_of_finiteType_of_isIntegral
    (k A B : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [Algebra A B] [IsScalarTower k A B] [FaithfulSMul A B] [Algebra.IsIntegral A B]
    (q : Ideal B) [q.IsPrime] : q.height = (q.under A).height := by
  let p := q.under A
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  have : Algebra.IsIntegral (A ⧸ p) (B ⧸ q) := Algebra.IsIntegral.quotient
  have : FaithfulSMul (A ⧸ p) (B ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Ideal.quotientMap_injective
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast k (A ⧸ p)
  have hd' : ringKrullDim (A ⧸ p) = ((d : ℕ∞) : WithBot ℕ∞) :=
    hd.trans (WithBot.coe_natCast d).symm
  have hquot := Algebra.IsIntegral.ringKrullDim_eq (A ⧸ p) (B ⧸ q)
  have hdim := Algebra.IsIntegral.ringKrullDim_eq A B
  rw [Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient k A p,
    Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient k B q,
    ← hquot, hd', ← WithBot.coe_add, ← WithBot.coe_add] at hdim
  exact (ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top d)
    (WithBot.coe_injective hdim)).symm

end Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation
