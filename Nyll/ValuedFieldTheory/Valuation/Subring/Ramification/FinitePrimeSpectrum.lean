/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Finite-rank valuation rings have finite prime spectra -/

@[expose] public section

private theorem finite_of_linearOrder_krullDim_lt_top (P : Type*) [LinearOrder P]
    (h : Order.krullDim P < ⊤) : Finite P := by
  classical
  rcases isEmpty_or_nonempty P with hP | hP
  · let := hP
    infer_instance
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (Order.krullDim_ne_bot_iff.mpr hP)
  have hd0 : d ≠ ⊤ := fun ht ↦ h.ne (hd.symm.trans (congrArg (fun x : ℕ∞ ↦ (x : WithBot ℕ∞)) ht))
  have hbound (a : P) : Order.height a ≤ d :=
    WithBot.coe_le_coe.mp ((Order.height_le_krullDim a).trans_eq hd.symm)
  have hfinite (a : P) : Order.height a ≠ ⊤ := ne_top_of_le_ne_top hd0 (hbound a)
  let f (a : P) : Fin (d.toNat + 1) :=
    ⟨(Order.height a).toNat, (ENat.toNat_le_toNat (hbound a) hd0).trans_lt (Nat.lt_succ_self _)⟩
  have hmono : StrictMono (Order.height : P → ℕ∞) := fun a _ hab ↦
    Order.height_strictMono hab (hfinite a).lt_top
  refine Finite.of_injective f fun a b hab ↦ hmono.injective ?_
  have heq : (Order.height a).toNat = (Order.height b).toNat := congrArg Fin.val hab
  rw [← ENat.natCast_toNat (hfinite a), ← ENat.natCast_toNat (hfinite b), heq]

theorem ValuationSubring.finite_primeSpectrum_of_ringKrullDim_lt_top {L : Type*} [Field L]
    (A : ValuationSubring L) (h : ringKrullDim A < ⊤) :
    Finite (PrimeSpectrum A) := by
  let e := A.primeSpectrumOrderEquiv
  have hdim : Order.krullDim (Set.Ici A) < ⊤ := by
    rw [← Order.krullDim_eq_of_orderIso e, Order.krullDim_orderDual]
    exact h
  let := finite_of_linearOrder_krullDim_lt_top (Set.Ici A) hdim
  exact Finite.of_injective e e.injective
