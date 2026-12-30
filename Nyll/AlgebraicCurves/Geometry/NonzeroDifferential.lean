/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

/-!
# Nonzero differentials in curve function fields
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Proofs.Exists_D_ne_zero

theorem _root_.AlgebraicCurve.exists_D_ne_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] : ∃ t : F, KaehlerDifferential.D K F t ≠ 0 := by
  by_contra! h
  have hid : (LinearMap.id : Ω[F⁄K] →ₗ[F] Ω[F⁄K]) = 0 := by
    apply Derivation.liftKaehlerDifferential_unique
    exact Derivation.ext h
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄K])
  exact hω (DFunLike.congr_fun hid ω)
end AlgebraicCurves.Geometry.Proofs.Exists_D_ne_zero
end ProofImplementation
