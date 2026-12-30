/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero

/-!
Over algebraically closed constants, a divisor class vanishes precisely when its defining
function is the prescribed power, assuming functions of zero divisor are constant.
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Pic0.Proofs.Pic0_mk_eq_zero_iff_exists_pow

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Pic0.mk_eq_zero_iff_exists_pow {K F : Type*} [Field K] [Field F]
    [Algebra K F] [IsAlgClosed K]
    (hconst : ∀ u : F, u ≠ 0 → (∀ v : Place K F, v.ord u = 0) → u ∈ (algebraMap K F).range)
    {n : ℕ} (hn : n ≠ 0) {f : F} (hf : f ≠ 0) {D : Divisor.degZero (K := K) (F := F)}
    (hfD : ∀ v : Place K F, v.ord f = n * (D : Divisor K F) v) :
    Pic0.mk D = 0 ↔ ∃ h : F, h ≠ 0 ∧ f = h ^ n :=
  by
    rw [Pic0.mk_eq_zero_iff]
    constructor
    · rintro ⟨g, hg, orders⟩
      have same (v : Place K F) : v.ord f = v.ord (g ^ n) := by
        rw [hfD, orders, ← zpow_natCast, v.ord_zpow]
      obtain ⟨c, factor⟩ := Divisor.exists_constant_mul_of_orders_eq hconst hf
        (pow_ne_zero n hg) same
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
      have root : f = (algebraMap K F b * g) ^ n := by
        rw [mul_pow, ← map_pow, hb, ← factor]
      refine ⟨algebraMap K F b * g, ?_, root⟩
      intro hz
      exact hf (root.trans (by rw [hz, zero_pow hn]))
    · rintro ⟨g, hg, root⟩
      exact ⟨g, hg, Divisor.orders_of_power_root (A := (D : Divisor K F)) hn hfD root⟩

end JacobianVarieties.Pic0.Proofs.Pic0_mk_eq_zero_iff_exists_pow
end ProofImplementation
