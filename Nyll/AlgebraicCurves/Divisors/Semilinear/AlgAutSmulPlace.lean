/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Places.Basic

/-! # Algebra automorphisms and the semilinear action on places -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

theorem ofAlgAut_smul_place {K F : Type*} [Field K] [Field F] [Algebra K F]
    (σ : F ≃ₐ[K] F) (v : Place K F) : ofAlgAut σ • v = σ • v :=
  Place.toValuationSubring_injective rfl

end AlgebraicCurve.SemilinearAut

namespace AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_ofAlgAut_smul_place

/-- Compatibility name for the exported semilinear action theorem. -/
alias solution := AlgebraicCurve.SemilinearAut.ofAlgAut_smul_place

end AlgebraicCurves.Divisors.Semilinear.Proofs.SemilinearAut_ofAlgAut_smul_place
