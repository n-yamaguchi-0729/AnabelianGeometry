/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Semilinear.OrdAlgebraMapSmul

/-! # Ramification under semilinear transport -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

/-- Reindex the positive orders by the source automorphism. -/
theorem positiveOrders_square {k E K L : Type*} [Field k] [Field E] [Field K] [Field L]
    [Algebra k K] [Algebra E L] {g : SemilinearAut k K} {h : SemilinearAut E L}
    {i j : K →+* L} (square : ∀ x, h • i x = j (g • x))
    (w : Place E L) :
    {n : ℕ | 0 < n ∧ ∃ x : K, x ≠ 0 ∧ (h • w).ord (j x) = (n : ℤ)} =
      {n : ℕ | 0 < n ∧ ∃ x : K, x ≠ 0 ∧ w.ord (i x) = (n : ℤ)} := by
  let e : {x : K // x ≠ 0} ≃ {x : K // x ≠ 0} :=
    (toRingAut g).symm.toEquiv.subtypeEquiv fun _ =>
      (map_ne_zero_iff _ (toRingAut g).symm.injective).symm
  let values (v : Place E L) (a : K →+* L) (x : {x : K // x ≠ 0}) := v.ord (a x)
  have transport : values (h • w) j = values w i ∘ e := funext fun x => order_square square w x
  have ranges : Set.range (values (h • w) j) = Set.range (values w i) := by
    rw [transport, EquivLike.range_comp]
  ext n
  simp only [Set.mem_ofPred_eq]
  have eq := Set.ext_iff.mp ranges (n : ℤ)
  simp only [Set.mem_range, values, Subtype.exists, exists_prop] at eq
  exact and_congr_right fun _ => eq

theorem ramificationIndex_smul {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    (hgg' : IntertwinesAlong (algebraMap F F') g g') (w : Place K F') :
    (g' • w).ramificationIndex F = w.ramificationIndex F :=
  congrArg sInf (positiveOrders_square (i := algebraMap F F') (j := algebraMap F F')
    (g := g) (h := g') hgg' w)

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_ramificationIndex_smul

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.ramificationIndex_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_ramificationIndex_smul
