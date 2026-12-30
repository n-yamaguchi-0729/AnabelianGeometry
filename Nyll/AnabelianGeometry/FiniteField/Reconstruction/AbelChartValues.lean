/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelAffineChart
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelScalarExceptions

/-! # Values of rational functions and fixed sections on a chart -/

public section

namespace AlgebraicCurve.Constructible

open Filter Divisor LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] {S : Finset F}

theorem hasValue_evalAt {P : Place K F} {f : F} (hf : f ∈ P.toValuationSubring) :
    P.HasValue f (P.evalAt f) :=
  ⟨hf, (P.algebraMap_evalAt (rational K P) hf).symm⟩

theorem character_value (P : chart K S) (a : Algebra.adjoin K (S : Set F)) :
    P.val.HasValue a.val (character K S P a) :=
  hasValue_evalAt (chart_regular K S P a)

namespace IsChart

/-- Matching a fixed rational function outside a finite set suffices. -/
theorem scalar_of_values (h : IsChart K S) {f : F} {g : chart K S → K}
    (hg : ∀ᶠ P : chart K S in cofinite, P.val.HasValue f (g P)) : Scalar (character K S) g := by
  obtain ⟨a, b, hb, he⟩ := h.fraction f
  refine Scalar.of_eventuallyEq h.bijective.injective (Scalar.fraction a b) ?_
  have hi : Function.Injective (Subtype.val : chart K S → Place K F) := Subtype.val_injective
  filter_upwards [hg, hi.tendsto_cofinite.eventually
    (divOf (K := K) b.val).support.eventually_cofinite_notMem] with P hP hm
  have hn : character K S P b ≠ 0 :=
    P.val.evalAt_ne_zero (rational K P.val) hb
      ((divOf_coeff b.val P.val).symm.trans (Finsupp.notMem_support_iff.mp hm))
  apply (div_eq_iff hn).mpr
  have hv := hP.mul (character_value P b)
  rw [(eq_div_iff hb).mp he] at hv
  exact (character_value P a).unique hv

theorem scalar_evalAt (h : IsChart K S) (f : F) :
    Scalar (character K S) (fun P => P.val.evalAt f) := by
  refine h.scalar_of_values (f := f) ?_
  have hi : Function.Injective (Subtype.val : chart K S → Place K F) := Subtype.val_injective
  filter_upwards [hi.tendsto_cofinite.eventually
    (divOf (K := K) f).support.eventually_cofinite_notMem] with P hp
  apply hasValue_evalAt
  apply P.val.mem_toValuationSubring_of_ord_nonneg
  exact ((divOf_coeff f P.val).symm.trans (Finsupp.notMem_support_iff.mp hp)).ge

theorem scalar_evalAtPoint (h : IsChart K S) {D : Divisor K F} (f : LSpace D) :
    Scalar (character K S) (fun P => evalAtPoint D P.val f) := by
  refine h.scalar_of_values (f := f.val) ?_
  have hi : Function.Injective (Subtype.val : chart K S → Place K F) := Subtype.val_injective
  filter_upwards [hi.tendsto_cofinite.eventually D.support.eventually_cofinite_notMem] with P hp
  have hv := evalAtPoint_value P.val f
  rw [Finsupp.notMem_support_iff.mp hp, zpow_zero, one_mul] at hv
  exact hv

theorem regular_at (h : IsChart K S) (f : F) :
    Family (character K S) (fun P => f ∈ P.val.toValuationSubring) := by
  have hi : Function.Injective (Subtype.val : chart K S → Place K F) := Subtype.val_injective
  have hf : ∀ᶠ P : chart K S in cofinite, f ∈ P.val.toValuationSubring := by
    filter_upwards [hi.tendsto_cofinite.eventually
      (divOf (K := K) f).support.eventually_cofinite_notMem] with P hp
    apply P.val.mem_toValuationSubring_of_ord_nonneg
    exact ((divOf_coeff f P.val).symm.trans (Finsupp.notMem_support_iff.mp hp)).ge
  exact (Family.finite h.bijective.injective (eventually_cofinite.mp hf)).compl.congr
    fun _ => not_not

theorem has_value (h : IsChart K S) (f : F) {g : chart K S → K}
    (hg : Scalar (character K S) g) :
    Family (character K S) (fun P => P.val.HasValue f (g P)) := by
  refine ((h.regular_at f).inter ((h.scalar_evalAt f).equal hg)).congr ?_
  intro P
  constructor
  · rintro ⟨hm, he⟩
    rw [← he]
    exact hasValue_evalAt hm
  · exact fun hp => ⟨hp.mem, (hasValue_evalAt hp.mem).unique hp⟩

end IsChart

end AlgebraicCurve.Constructible
