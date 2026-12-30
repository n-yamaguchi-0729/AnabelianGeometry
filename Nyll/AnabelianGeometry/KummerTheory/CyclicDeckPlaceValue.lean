module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Places.Evaluation.SemilinearValue
public import Nyll.AlgebraicCurves.Places.Ramification.GaloisPlaceFiber

/-! # Actual finite cusp coordinates under deck transformations -/

public section

noncomputable section

open AlgebraicCurve

namespace AnabelianGeometry.KummerTheory

/-- The original Galois place action transports a root-coordinate value
using the inverse of the multiplier on functions. Applying this formula
to the inverse deck element gives multiplication by the same root on places. -/
theorem cyclicDeck_hasValue_smul
    {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    (d : Gal(L/F)) (v : Place k L) (z : L) (a : k) (c : kˣ)
    (hz : v.HasValue z a) (hd : d z = algebraMap k L (c : k) * z) :
    (d • v).HasValue z ((c : k)⁻¹ * a) := by
  let g := SemilinearAut.ofAlgAut (d.restrictScalars k)
  have h : (d • v).HasValue (d z) a := by
    have h := hz.semilinear_smul g
    dsimp only [g] at h
    rw [SemilinearAut.ofAlgAut_smul, SemilinearAut.baseAut_ofAlgAut] at h
    exact h
  rw [hd] at h
  have h' := h.smul (c : k)⁻¹
  rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ c.ne_zero,
    map_one, one_mul] at h'
  exact h'

end AnabelianGeometry.KummerTheory
