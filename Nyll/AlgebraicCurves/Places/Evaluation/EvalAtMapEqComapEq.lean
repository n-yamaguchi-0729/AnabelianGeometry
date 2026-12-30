/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic

/-! # Evaluation by reduction modulo the nonunits of a valuation ring -/

@[expose] public section

namespace AlgebraicCurve.Place

/-- Even at a nonrational place, a function congruent to a constant evaluates to it. -/
theorem evalAt_eq_of_sub_mem_nonunits {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) {x : F} {c : K}
    (h : x - algebraMap K F c ∈ v.toValuationSubring.nonunits) :
    v.evalAt x = c := by
  have hd : x - algebraMap K F c ∈ v.toValuationSubring := v.toValuationSubring.nonunits_le h
  have hx : x ∈ v.toValuationSubring := by
    simpa only [sub_add_cancel] using add_mem hd (v.algebraMap_mem' c)
  have zero := (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos hd).mp
    (v.toValuationSubring.coe_mem_nonunits_iff.mp h)
  exact (v.evalAt_congr hx (v.algebraMap_mem' c) zero).trans (v.evalAt_algebraMap c)

theorem evalAt_map_eq_of_comap_eq {K F K' F' : Type*}
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    (τ : K →+* K') (φ : F →+* F') (hφ : ∀ c : K, φ (algebraMap K F c) = algebraMap K' F' (τ c))
    (v : Place K F) (v' : Place K' F') (h : v'.toValuationSubring.comap φ = v.toValuationSubring)
    (hv : v.IsRational) {x : F} (hx : x ∈ v.toValuationSubring) :
    v'.evalAt (φ x) = τ (v.evalAt x) := by
  apply v'.evalAt_eq_of_sub_mem_nonunits
  rw [← hφ, ← map_sub, ← ValuationSubring.mem_nonunits_comap_iff, h]
  have hz := v.sub_evalAt_mem_maximalIdeal hv hx
  exact (v.toValuationSubring.coe_mem_nonunits_iff (a :=
    ⟨x, hx⟩ - algebraMap K v.toValuationSubring (v.evalAt x))).mpr hz

end AlgebraicCurve.Place
