/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.Tactic.Choose
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Nyll.SchemeTheory.FunctionFields.MathlibFieldTheoryRatFuncImperfectionDegree

/-! # Frobenius index and expansions in powers of a parameter -/

@[expose] public noncomputable section

namespace AlgebraicCurve

/-- The field of powers, with its canonical inclusion into the given field. -/
def frobeniusSubfield (M : Type*) [Field M] (p : ℕ) [ExpChar M p] : Subfield M :=
  (frobenius M p).fieldRange

/-- Frobenius with codomain restricted to its image. -/
def frobeniusRingEquivRange (M : Type*) [Field M] (p : ℕ) [ExpChar M p] :
    M ≃+* (frobenius M p).fieldRange :=
  (frobenius M p).rangeRestrictFieldEquiv

theorem frobeniusRingEquivRange_apply
    (M : Type*) [Field M] (p : ℕ) [ExpChar M p] (a : M) :
    ((frobeniusRingEquivRange M p a : (frobenius M p).fieldRange) : M) = a ^ p := rfl

/-- Compute the degree of the composite embedding in both orders. -/
theorem finrank_frobeniusSubfield_eq
    {E M : Type*} [Field E] [Field M] [Algebra E M] (p : ℕ)
    [ExpChar E p] [ExpChar M p] [FiniteDimensional E M]
    [FiniteDimensional (frobenius E p).fieldRange E] :
    Module.finrank (frobenius M p).fieldRange M =
      Module.finrank (frobenius E p).fieldRange E := by
  have natural : (algebraMap E M).comp (frobenius E p) =
      (frobenius M p).comp (algebraMap E M) := RingHom.ext fun a => map_pow (algebraMap E M) a p
  have degrees : Module.finrank ((algebraMap E M).comp (frobenius E p)).fieldRange M =
      Module.finrank ((frobenius M p).comp (algebraMap E M)).fieldRange M :=
    congrArg (fun f : E →+* M => Module.finrank f.fieldRange M) natural
  rw [RingHom.finrank_fieldRange_comp, RingHom.finrank_fieldRange_comp,
    finrank_fieldRange_algebraMap, mul_comm (Module.finrank E M)] at degrees
  exact Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := E) (M := M)) degrees.symm

/-- Transfer the Frobenius index along the rational function field equivalence. -/
theorem finrank_frobeniusSubfield_adjoin_transcendental
    {K M : Type*} [Field K] [Field M] [Algebra K M]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [PerfectField K]
    {t : M} (htr : Transcendental K t) :
    haveI : ExpChar (↥(IntermediateField.adjoin K ({t} : Set M))) p :=
      expChar_of_injective_algebraMap (algebraMap K _).injective p
    Module.finrank
      (frobenius (↥(IntermediateField.adjoin K ({t} : Set M))) p).fieldRange
      (↥(IntermediateField.adjoin K ({t} : Set M))) = p := by
  let L := IntermediateField.adjoin K ({t} : Set M)
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  exact (finrank_fieldRange_frobenius_eq_of_ringEquiv p
    (RatFunc.algEquivOfTranscendental t htr).symm.toRingEquiv).trans
      (RatFunc.finrank_fieldRange_frobenius K p)

/-- In a field of characteristic p every element has exponent at most one
over the power subfield. An element outside that subfield has degree p. -/
theorem linearIndependent_pow_over_frobenius
    {M : Type*} [Field M] (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    {t : M} (ht : ∀ a : M, a ^ p ≠ t) :
    LinearIndependent (frobenius M p).fieldRange (fun i : Fin p => t ^ (i : ℕ)) := by
  let S := (frobenius M p).fieldRange
  let : CharP S p := charP_of_injective_ringHom (frobeniusRingEquivRange M p).injective p
  have power (a : M) : a ^ p ^ 1 ∈ (algebraMap S M).range := by
    rw [pow_one]
    exact ⟨frobeniusRingEquivRange M p a, rfl⟩
  let : IsPurelyInseparable S M :=
    (isPurelyInseparable_iff_pow_mem S p).mpr fun a => ⟨1, power a⟩
  have exponent : IsPurelyInseparable.elemExponent S t = 1 := by
    apply Nat.le_antisymm (IsPurelyInseparable.elemExponent_le_of_pow_mem' p (power t))
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    have mem := IsPurelyInseparable.elemExponent_def' S p t
    rw [h, pow_zero, pow_one] at mem
    obtain ⟨c, rfl⟩ := mem
    obtain ⟨a, ha⟩ := (frobeniusRingEquivRange M p).surjective c
    exact ht a (congrArg (algebraMap S M) ha)
  have degree := IsPurelyInseparable.minpoly_natDegree_eq' S p t
  rw [exponent, pow_one] at degree
  have independent := linearIndependent_pow (K := ↥S) t
  rw [degree] at independent
  exact independent

/-- If the index is p, take p-th roots of the coordinates in the power span. -/
theorem pDigits_exists_of_finrank_eq
    {M : Type*} [Field M] (p : ℕ) [hp : Fact p.Prime] [CharP M p]
    (hfr : haveI : ExpChar M p := ExpChar.prime hp.out
      Module.finrank (frobenius M p).fieldRange M = p)
    {t : M} (htp : ∀ a : M, a ^ p ≠ t) (g : M) :
    ∃ a : Fin p → M, g = ∑ i : Fin p, a i ^ p * t ^ (i : ℕ) := by
  let S := (frobenius M p).fieldRange
  let : FiniteDimensional S M := FiniteDimensional.of_finrank_pos (lt_of_lt_of_le hp.out.pos hfr.ge)
  have hi := linearIndependent_pow_over_frobenius p htp
  have span := hi.span_eq_top_of_card_eq_finrank ((Fintype.card_fin p).trans hfr.symm)
  have mem : g ∈ Submodule.span S (Set.range (fun i : Fin p => t ^ (i : ℕ))) := by
    rw [span]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp mem
  choose a ha using fun i => (frobeniusRingEquivRange M p).surjective (c i)
  refine ⟨a, hc.symm.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : S => z • t ^ (i : ℕ)) (ha i).symm

/-- The Frobenius index of a finite extension of a rational function field. -/
theorem finrank_frobeniusSubfield_eq_of_transcendental
    {K M : Type*} [Field K] [Field M] [Algebra K M]
    [PerfectField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (t : M) (htr : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set M)) M] :
    haveI : ExpChar M p := expChar_of_injective_algebraMap (algebraMap K M).injective p
    Module.finrank ↥(frobenius M p).fieldRange M = p := by
  let L := IntermediateField.adjoin K ({t} : Set M)
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  let : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  exact (finrank_fieldRange_frobenius_eq_of_finiteDimensional L M p).trans
    (finrank_frobeniusSubfield_adjoin_transcendental p htr)

end AlgebraicCurve
