/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-! # Evaluation of differences on a common support -/

@[expose] public section

namespace AlgebraicCurve.Divisor

theorem evalFun_add {K F : Type*} [Field K] [Field F] [Algebra K F] (f : F)
    {D E : Divisor K F} (hD : ∀ v ∈ D.support, Place.evalAt v f ≠ 0)
    (hE : ∀ v ∈ E.support, Place.evalAt v f ≠ 0) :
    Divisor.evalFun f (D + E) = Divisor.evalFun f D * Divisor.evalFun f E :=
  evalFun_add_of_forall_ne_zero f hD hE

theorem evalFun_mul {K F : Type*} [Field K] [Field F] [Algebra K F] {f g : F}
    {D : Divisor K F} (hrat : ∀ v ∈ D.support, Place.IsRational v)
    (hf : ∀ v ∈ D.support, f ∈ v.toValuationSubring)
    (hg : ∀ v ∈ D.support, g ∈ v.toValuationSubring) :
    Divisor.evalFun (f * g) D = Divisor.evalFun f D * Divisor.evalFun g D :=
  evalFun_mul_of_forall_mem hrat hf hg

theorem evalFun_zpow_left {K F : Type*} [Field K] [Field F] [Algebra K F]
    {f : F} (hf : f ≠ 0) {D : Divisor K F} (n : ℤ)
    (hrat : ∀ v ∈ D.support, Place.IsRational v) (hord : ∀ v ∈ D.support, Place.ord v f = 0) :
    Divisor.evalFun (f ^ n) D = Divisor.evalFun f D ^ n :=
  evalFun_zpow_left_of_ord_eq_zero hf n hrat hord

theorem evalFun_zsmul {K F : Type*} [Field K] [Field F] [Algebra K F]
    (f : F) (D : Divisor K F) (n : ℤ) : Divisor.evalFun f (n • D) = Divisor.evalFun f D ^ n :=
  evalFun_zsmul_divisor f D n

/-- On the union of the supports each nonzero value admits arbitrary signed
exponents, even when the two coefficients cancel. -/
theorem evalFun_sub_of_forall_ne_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (f : F) {D E : Divisor K F}
    (hD : ∀ v ∈ D.support, v.evalAt f ≠ 0) (hE : ∀ v ∈ E.support, v.evalAt f ≠ 0) :
    evalFun f (D - E) = evalFun f D / evalFun f E := by
  classical
  rw [evalFun_on_superset f (D - E) Finsupp.support_sub,
    evalFun_on_superset f D (Finset.subset_union_left (s₂ := E.support)),
    evalFun_on_superset f E (Finset.subset_union_right (s₁ := D.support)),
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun v hv => ?_
  rw [sub_apply, zpow_sub₀ ((Finset.mem_union.mp hv).elim (hD v) (hE v))]

theorem evalFun_single_sub_single {K F : Type*} [Field K] [Field F] [Algebra K F]
    (f : F) {v₁ v₂ : Place K F} (h₁ : v₁.evalAt f ≠ 0) (h₂ : v₂.evalAt f ≠ 0) :
    Divisor.evalFun f (Finsupp.single v₁ 1 + Finsupp.single v₂ (-1)) =
      v₁.evalAt f / v₂.evalAt f := by
  rw [Finsupp.single_neg, ← sub_eq_add_neg]
  have regular (w : Place K F) (hw : w.evalAt f ≠ 0) :
      ∀ v ∈ (Finsupp.single w (1 : ℤ)).support, v.evalAt f ≠ 0 := by
    intro v hv
    exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hv)).symm ▸ hw
  rw [evalFun_sub_of_forall_ne_zero f (regular v₁ h₁) (regular v₂ h₂),
    evalFun_single, evalFun_single, zpow_one, zpow_one]

end AlgebraicCurve.Divisor
