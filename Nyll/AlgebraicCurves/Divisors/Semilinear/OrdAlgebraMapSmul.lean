/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

/-! # Orders along a semilinear action -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

/-- An equivariant square still commutes when both vertical arrows are inverted. -/
theorem inverse_square {k E K L : Type*} [Field k] [Field E] [Field K] [Field L]
    [Algebra k K] [Algebra E L] {g : SemilinearAut k K} {h : SemilinearAut E L}
    {i j : K →+* L} (square : ∀ x, h • i x = j (g • x)) (x : K) :
    h⁻¹ • j x = i (g⁻¹ • x) :=
  (MulAction.injective h) (by dsimp only; rw [smul_inv_smul, square, smul_inv_smul])

theorem order_square {k E K L : Type*} [Field k] [Field E] [Field K] [Field L]
    [Algebra k K] [Algebra E L] {g : SemilinearAut k K} {h : SemilinearAut E L}
    {i j : K →+* L} (square : ∀ x, h • i x = j (g • x))
    (w : Place E L) (x : K) : (h • w).ord (j x) = w.ord (i (g⁻¹ • x)) := by
  calc
    _ = w.ord (h⁻¹ • j x) := by
      simpa only [smul_inv_smul] using ord_smul h w (h⁻¹ • j x)
    _ = _ := congrArg w.ord (inverse_square square x)

theorem ord_algebraMap_smul {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    (hgg' : IntertwinesAlong (algebraMap F F') g g') (w : Place K F') (f : F) :
    (g' • w).ord (algebraMap F F' f) = w.ord (algebraMap F F' (g⁻¹ • f)) :=
  order_square (i := algebraMap F F') (j := algebraMap F F') (g := g) (h := g') hgg' w f

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_ord_algebraMap_smul

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.ord_algebraMap_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_ord_algebraMap_smul
