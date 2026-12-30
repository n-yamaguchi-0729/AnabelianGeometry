/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear

/-! # Identifies the comap of a power twist by its order cutoff -/

@[expose] public section

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Place.restrictAlong_eq_smul_of_forall_eq_inv_smul_pow
    {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
    (p : ℕ) (hp : p ≠ 0) (g : SemilinearAut K L)
    (Φ : L →ₐ[K] L) (hΦi : Φ.toRingHom.IsIntegral) (hΦ : ∀ f : L, Φ f = (g⁻¹ • f) ^ p)
    (w : AlgebraicCurve.Place K L) :
    w.restrictAlong Φ hΦi = g • w := by
  have positive : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  apply Place.ext
  apply ValuationSubring.ext
  intro x
  change Φ x ∈ w.toValuationSubring ↔ x ∈ (g • w).toValuationSubring
  have order := SemilinearAut.ord_smul g w (g⁻¹ • x)
  rw [smul_inv_smul] at order
  rw [Place.integral_iff_order, Place.integral_iff_order, hΦ, ← zpow_natCast,
    w.ord_zpow, order, mul_nonneg_iff_of_pos_left positive]
