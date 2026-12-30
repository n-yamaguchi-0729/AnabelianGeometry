/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Nyll.SchemeTheory.FiniteEtale.Algebra.FiniteGeometricallyReducedEtale
import StacksFrontier.RingTheory.HopfAlgebra.ReducedCharacteristicZero

/-! # Finite Hopf algebras over characteristic-zero scalar extensions -/

@[expose] public section

open scoped TensorProduct

namespace HopfAlgebra

universe u

/-- A finite commutative Hopf algebra becomes étale on scalar extension to a
characteristic-zero field. -/
theorem etale_scalarExtension_of_finite_of_charZero
    (R K H : Type u) [CommRing R] [Field K] [CharZero K] [Algebra R K]
    [CommRing H] [HopfAlgebra R H] [Module.Finite R H] : Algebra.Etale K (K ⊗[R] H) := by
  let : IsReduced (K ⊗[R] H) := HopfAlgebra.isReduced_of_charZero K (K ⊗[R] H)
  exact Algebra.etale_of_finite_of_isReduced_of_perfectField K _

end HopfAlgebra
