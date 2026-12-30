/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.CompletionQuotientFiniteness
public import Nyll.ValuedFieldTheory.Valuation.ValuedAdicComplete
public import StacksFrontier.RingTheory.AdicCompletion.IteratedMvPolynomial
public import Mathlib.RingTheory.AdicCompletion.RingHom

/-! # Transport of coefficient fields to a valued completion

The two integer rings agree modulo each power of the maximal ideal.
Take the Stacks equivalence of the limits and use completeness of the
target to recover the valuation subring itself.
-/

@[expose] public noncomputable section

namespace AlgebraicCurve.Place

open CompletionQuotients IsLocalRing

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

local notation "I" => maximalIdeal v.toValuationSubring
local notation "J" => v.heightOneSpectrum.completionIdeal F

theorem completionPowerCompat {m n : ℕ} (h : m ≤ n)
    (z : v.toValuationSubring ⧸ I ^ n) :
    Ideal.Quotient.factorPow J h (completionQuotientAlgEquiv v n z) =
      completionQuotientAlgEquiv v m (Ideal.Quotient.factorPow I h z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem completeIntegers : IsAdicComplete J v.adicCompletionIntegers :=
  ValuationTheory.Valuations.rankOneDiscreteValuationSubring_isAdicComplete

/-- Identify the ideal-adic completion with the valuation ring in the completed field. -/
def cohenCompletion : AdicCompletion I v.toValuationSubring ≃+* v.adicCompletionIntegers := by
  have := completeIntegers v
  exact (adicCompletionAlgEquivOfQuotientEquiv I J (completionQuotientAlgEquiv v)
    (fun {_ _} h z => completionPowerCompat v h z)).toRingEquiv.trans
      (AdicCompletion.ofAlgEquiv J).symm.toRingEquiv

theorem cohenCompletion_mk (n : ℕ) (z : AdicCompletion I v.toValuationSubring) :
    Ideal.Quotient.mk (J ^ n) (cohenCompletion v z) =
      completionQuotientAlgEquiv v n (AdicCompletion.evalₐ I n z) := by
  have := completeIntegers v
  change Ideal.Quotient.mk (J ^ n)
    ((AdicCompletion.ofAlgEquiv J).symm
      (adicCompletionAlgEquivOfQuotientEquiv I J (completionQuotientAlgEquiv v)
        (fun {_ _} h x => completionPowerCompat v h x) z)) = _
  rw [AdicCompletion.mk_ofAlgEquiv_symm,
    AdicCompletion.evalₐ_adicCompletionAlgEquivOfQuotientEquiv]

theorem cohenCompletion_of (x : v.toValuationSubring) :
    cohenCompletion v (algebraMap v.toValuationSubring (AdicCompletion I v.toValuationSubring) x) =
      algebraMap v.toValuationSubring v.adicCompletionIntegers x := by
  have := completeIntegers v
  apply (AdicCompletion.ofAlgEquiv J).injective
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ J n (AdicCompletion.of J _
    (cohenCompletion v (AdicCompletion.of I _ x))) =
      AdicCompletion.evalₐ J n (AdicCompletion.of J _
        (algebraMap v.toValuationSubring v.adicCompletionIntegers x))
  simp only [AdicCompletion.evalₐ_of, cohenCompletion_mk]
  exact completionQuotientRingEquiv_mk v n x

end AlgebraicCurve.Place
