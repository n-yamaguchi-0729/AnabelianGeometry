/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Infinity

The valuation at infinity defines a place of a rational function field.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain WithZero

namespace AlgebraicCurve

namespace RationalFunctionField

variable (K : Type*) [Field K] [DecidableEq (RatFunc K)]

theorem nontrivial_valueGroup_inftyValuation :
    Nontrivial (MonoidWithZeroHom.valueGroup (MonoidWithZeroHom.ofClass
      (RatFunc.inftyValuation K))) := by
  let w := RatFunc.inftyValuation K
  let a := Units.mk0 (exp (-1 : ℤ)) exp_ne_zero
  have ha : a ∈ MonoidWithZeroHom.valueGroup (MonoidWithZeroHom.ofClass w) :=
    MonoidWithZeroHom.mem_valueGroup _ ⟨1 / RatFunc.X, RatFunc.inftyValuation.X_inv K⟩
  rw [Subgroup.nontrivial_iff_exists_ne_one]
  refine ⟨a, ha, ?_⟩
  intro ha1
  have h : exp (-1 : ℤ) = 1 :=
    congrArg (fun u : (WithZero (Multiplicative ℤ))ˣ => u.val) ha1
  exact (by norm_num : (-1 : ℤ) ≠ 0) (exp_eq_one.mp h)

/-- The coordinate has a pole at infinity. -/
theorem X_not_mem_inftyValuationSubring :
    (RatFunc.X : RatFunc K) ∉ (RatFunc.inftyValuation K).valuationSubring := by
  intro h
  have hle := (Valuation.mem_valuationSubring_iff _ _).mp h
  rw [RatFunc.inftyValuation.X] at hle
  exact (not_le_of_gt (exp_lt_exp.mpr (by norm_num : (0 : ℤ) < 1))) hle

/-- The place defined by the rational-function-field valuation at infinity. -/
def placeInfty : Place K (RatFunc K) := by
  let v := RatFunc.inftyValuation K
  let := nontrivial_valueGroup_inftyValuation K
  exact
    { toValuationSubring := v.valuationSubring
      algebraMap_mem' := fun a => by
        apply (Valuation.mem_valuationSubring_iff _ _).mpr
        by_cases ha : a = 0
        · rw [ha, map_zero, map_zero]
          exact zero_le_one
        · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C K ha]
      ne_top' := fun h => X_not_mem_inftyValuationSubring K
        (h.symm ▸ ValuationSubring.mem_top RatFunc.X)
      isPrincipalIdealRing' :=
        (Valuation.valuationSubring_isDiscreteValuationRing v).toIsPrincipalIdealRing }
@[simp]
theorem placeInfty_toValuationSubring :
    (placeInfty K).toValuationSubring = (RatFunc.inftyValuation K).valuationSubring := rfl

end RationalFunctionField

end AlgebraicCurve
