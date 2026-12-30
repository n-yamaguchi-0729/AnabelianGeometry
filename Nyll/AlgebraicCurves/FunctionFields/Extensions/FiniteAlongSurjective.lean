/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite field maps -/

public section

namespace AlgebraicCurve

variable {K F F' F'' : Type*} [Field K] [Field F] [Field F'] [Field F'']
  [Algebra K F] [Algebra K F'] [Algebra K F'']

theorem finiteAlong_of_surjective (φ : F →ₐ[K] F') (hφ : Function.Surjective φ) :
    FiniteAlong K φ :=
  RingHom.Finite.of_surjective φ.toRingHom hφ

theorem finiteAlong_comp (φ : F →ₐ[K] F') (χ : F' →ₐ[K] F'')
    (hφ : FiniteAlong K φ) (hχ : FiniteAlong K χ) : FiniteAlong K (χ.comp φ) :=
  RingHom.Finite.comp (show χ.toRingHom.Finite from hχ) (show φ.toRingHom.Finite from hφ)

end AlgebraicCurve
