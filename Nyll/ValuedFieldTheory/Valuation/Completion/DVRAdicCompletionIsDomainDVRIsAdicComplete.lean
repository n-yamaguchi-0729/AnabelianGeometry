/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import StacksFrontier.RingTheory.AdicCompletion.KerEval
import StacksFrontier.RingTheory.AdicCompletion.PermanenceOfProperties

/-! # Completion of a discrete valuation ring -/

@[expose] public section

universe u

open IsLocalRing

/-- A DVR completion has the same uniformizer and the same quotients by its powers. -/
theorem
  IsDiscreteValuationRing.adicCompletion_isDomain_isDiscreteValuationRing_isAdicComplete
    (C : Type u) [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] (ϖ : C) (hϖ : Irreducible ϖ)
      :
    ∃ (_ : IsDomain (AdicCompletion (IsLocalRing.maximalIdeal C) C))
      (_ : IsDiscreteValuationRing (AdicCompletion (IsLocalRing.maximalIdeal C) C))
      (_ : IsAdicComplete (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal C)
        C)) (AdicCompletion (IsLocalRing.maximalIdeal C) C)),
      Irreducible (algebraMap C (AdicCompletion (IsLocalRing.maximalIdeal C) C) ϖ) ∧
      (∀ (n : ℕ) (c : C), algebraMap C (AdicCompletion (IsLocalRing.maximalIdeal C) C) c ∈
          Ideal.span {algebraMap C (AdicCompletion (IsLocalRing.maximalIdeal C) C) ϖ ^ n} → c ∈
            Ideal.span {ϖ ^ n}) ∧
      (∀ (n : ℕ) (w : AdicCompletion (IsLocalRing.maximalIdeal C) C), ∃ c : C,
          w - algebraMap C (AdicCompletion (IsLocalRing.maximalIdeal C) C) c ∈
            Ideal.span {algebraMap C (AdicCompletion (IsLocalRing.maximalIdeal C) C) ϖ ^ n}) := by
  let D := AdicCompletion (IsLocalRing.maximalIdeal C) C
  obtain ⟨hD, hdvr⟩ :=
    (isDiscreteValuationRing_iff_adicCompletion_maximalIdeal (A := C)).mp
      ⟨inferInstance, inferInstance⟩
  let : IsDomain D := hD
  let : IsDiscreteValuationRing D := hdvr
  have hMax : IsLocalRing.maximalIdeal D = Ideal.span {algebraMap C D ϖ} := by
    calc
      IsLocalRing.maximalIdeal D = (IsLocalRing.maximalIdeal C).map (algebraMap C D) :=
        AdicCompletion.maximalIdeal_eq_map
      _ = (Ideal.span {ϖ}).map (algebraMap C D) :=
        congrArg (Ideal.map (algebraMap C D)) hϖ.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  have hPow (n : ℕ) : IsLocalRing.maximalIdeal D ^ n = Ideal.span {algebraMap C D ϖ ^ n} := by
    rw [hMax, Ideal.span_singleton_pow]
  have hZero (n : ℕ) (x : D) :
      AdicCompletion.evalₐ (IsLocalRing.maximalIdeal C) n x = 0 ↔
        x ∈ IsLocalRing.maximalIdeal D ^ n := by
    change x ∈ RingHom.ker (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal C) n).toRingHom ↔ _
    rw [AlgHom.toRingHom_eq_coe,
      AdicCompletion.ker_evalₐ _ (IsLocalRing.maximalIdeal C).fg_of_isNoetherianRing,
      AdicCompletion.maximalIdeal_eq_map]
  have hMap (n : ℕ) (c : C) :
      AdicCompletion.evalₐ (IsLocalRing.maximalIdeal C) n (algebraMap C D c) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal C ^ n) c :=
    (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal C) n).commutes c
  refine ⟨hD, hdvr, inferInstance, (irreducible_iff_uniformizer _).mpr hMax, ?_, ?_⟩
  · intro n c hc
    have hq := (hZero n _).mpr ((hPow n).symm ▸ hc)
    rw [hMap n c] at hq
    have hcPow := Ideal.Quotient.eq_zero_iff_mem.mp hq
    simpa only [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow] using hcPow
  · intro n w
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ
      (IsLocalRing.maximalIdeal C) n w)
    refine ⟨c, (hPow n) ▸ (hZero n _).mp ?_⟩
    rw [map_sub, hMap n c, hc, sub_self]
