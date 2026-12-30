/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg

/-! # Detects a place above each base place by positivity of the sum of local degrees -/

@[expose] public section

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.restrictAlong_surjective
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (hfin : AlgebraicCurve.FiniteAlong K φ) (hsep : AlgebraicCurve.SeparableAlong K φ) :
    Function.Surjective (fun w : AlgebraicCurve.Place K F' => w.restrictAlong φ hφ) := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : FiniteDimensional F F' := hfin
  have : Algebra.IsSeparable F F' := hsep
  intro v
  have total := v.sum_ramificationIndex_mul_inertiaDeg_fiberOver (F' := F')
  have positive : (Module.finrank F F' : ℤ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := F) (M := F')).ne'
  obtain ⟨w, mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (total.trans_ne positive)
  exact ⟨w, (Place.mem_fiberOver v).mp mem⟩
