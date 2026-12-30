/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Mathlib.RingTheory.Algebraic.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.RingTheory.Algebraic.Defs
public import Nyll.AlgebraicCurves.Places.Basic
import Mathlib.RingTheory.Valuation.Integers

/-!
# Place ord eq zero of is Algebraic
-/

@[expose] public section

namespace AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

theorem ord_eq_zero_of_isAlgebraic {x : F} (hx : IsAlgebraic K x) : v.ord x = 0 := by
  obtain rfl | hx₀ := eq_or_ne x 0
  · exact v.ord_zero
  have hO : (v.adicValuation).Integers v.toValuationSubring :=
    { hom_inj := Subtype.coe_injective
      map_le_one := fun a => v.mem_iff_adicValuation_le_one.mp a.property
      exists_of_le_one := fun a ha => ⟨⟨a, v.mem_iff_adicValuation_le_one.mpr ha⟩, rfl⟩ }
  have hxle := hO.isIntegral_iff_v_le_one.mp hx.isIntegral.tower_top
  have hxi := hO.isIntegral_iff_v_le_one.mp hx.inv.isIntegral.tower_top
  rw [map_inv₀] at hxi
  have hval : v.adicValuation x = 1 :=
    le_antisymm hxle ((inv_le_one₀ ((v.adicValuation).pos_iff.mpr hx₀)).mp hxi)
  rw [Place.ord, hval, WithZero.log_one, neg_zero]

/-- A nonzero order forces transcendence over the base field. -/
theorem transcendental_of_ord_ne_zero {t : F} (ht : v.ord t ≠ 0) :
    Transcendental K t :=
  mt (v.ord_eq_zero_of_isAlgebraic (x := t)) ht

end AlgebraicCurve.Place
