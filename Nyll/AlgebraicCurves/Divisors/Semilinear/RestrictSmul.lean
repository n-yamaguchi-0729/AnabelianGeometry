/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Semilinear.OrdAlgebraMapSmul

/-! # Restriction of places and semilinear automorphisms -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

open scoped Pointwise

private theorem valuationSubring_smul_eq_comap {K F : Type*} [Field K] [Field F] [Algebra K F]
    (g : SemilinearAut K F) (A : ValuationSubring F) :
    g • A = A.comap (toRingAut g).symm.toRingHom :=
  SetLike.ext fun _ => ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem

theorem comap_square {k E K L : Type*} [Field k] [Field E] [Field K] [Field L]
    [Algebra k K] [Algebra E L] {g : SemilinearAut k K} {h : SemilinearAut E L}
    {i j : K →+* L} (square : ∀ x, h • i x = j (g • x))
    (w : Place E L) :
    (h • w).toValuationSubring.comap j = g • w.toValuationSubring.comap i := by
  have commute : (toRingAut h).symm.toRingHom.comp j =
      i.comp (toRingAut g).symm.toRingHom := RingHom.ext (inverse_square square)
  simp only [smul_toValuationSubring, valuationSubring_smul_eq_comap,
    ValuationSubring.comap_comap, commute]

theorem restrict_smul {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [Algebra.IsIntegral F F']
    {g : SemilinearAut K F} {g' : SemilinearAut K F'}
    (hgg' : IntertwinesAlong (algebraMap F F') g g') (w : Place K F') :
    (g' • w).restrict F = g • (w.restrict F) :=
  Place.toValuationSubring_injective (by
    rw [Place.restrict_toValuationSubring, smul_toValuationSubring,
      smul_toValuationSubring, Place.restrict_toValuationSubring]
    exact comap_square (i := algebraMap F F') (j := algebraMap F F') (g := g) (h := g') hgg' w)

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_restrict_smul

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.restrict_smul

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_restrict_smul
