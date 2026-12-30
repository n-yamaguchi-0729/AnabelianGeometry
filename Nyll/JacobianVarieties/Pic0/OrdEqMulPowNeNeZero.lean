/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero
public import Nyll.JacobianVarieties.Pic0.TorsionOrdEqMul

/-!
# Functions representing nonzero torsion divisor classes
-/

@[expose] public section

namespace AlgebraicCurve.Pic0

/-- A nonzero torsion class has a principal multiple whose function is outside the power image. -/
theorem exists_ord_eq_mul_and_forall_pow_ne_of_ne_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {n : ℕ} (hn : n ≠ 0) {x : Pic0 K F}
    (hx : x ∈ Pic0.torsion K F n) (hx0 : x ≠ 0) :
    ∃ (D : Divisor.degZero (K := K) (F := F)) (f : F),
      Pic0.mk D = x ∧ f ≠ 0 ∧ (∀ v : Place K F, v.ord f = n * (D : Divisor K F) v) ∧
        ∀ b : F, b ^ n ≠ f := by
  obtain ⟨D, hD⟩ := Pic0.mk_surjective x
  let torsionClass : Pic0.torsion K F n := ⟨x, hx⟩
  obtain ⟨f, hf, hOrders⟩ := Pic0.torsion.exists_forall_ord_eq_mul torsionClass D hD
  refine ⟨D, f, hD, hf, hOrders, ?_⟩
  intro b hb
  have hb₀ : b ≠ 0 := fun h => hf (by rw [← hb, h, zero_pow hn])
  have hScaled : n • (⇑(D : Divisor K F) : Place K F → ℤ) =
      n • (fun v : Place K F => v.ord b) := by
    funext v
    change n • (D : Divisor K F) v = n • v.ord b
    rw [nsmul_eq_mul, nsmul_eq_mul, ← hOrders v, ← hb, ← zpow_natCast, Place.ord_zpow]
  have hUnscaled := nsmul_right_injective hn hScaled
  exact hx0 (hD ▸ (Pic0.mk_eq_zero_iff D).mpr ⟨b, hb₀, congrFun hUnscaled⟩)

end AlgebraicCurve.Pic0
