/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TotallySplit

/-! # The generic parameter algebra across coefficient localizations -/

@[expose] public section

open scoped TensorProduct

namespace AnabelianGeometry.WeightFiltration

/-- A split parameter algebra over a coefficient localization has the same
split generic tensor over the original coefficient ring. The comparison
keeps the generic field's action on the left tensor factor. -/
theorem parameterGeneric_isFiniteSplit_of_localizedBase
    {T R K D : Type*} [CommRing T] [CommRing R] [Field K] [CommRing D]
    [Algebra T R] [Algebra T K] [Algebra T D] [Algebra R K] [Algebra R D]
    [IsScalarTower T R K] [IsScalarTower T R D] (M : Submonoid T) [IsLocalization M R]
    (hSplit : Algebra.IsFiniteSplit K (K ⊗[R] D)) :
    Algebra.IsFiniteSplit K (K ⊗[T] D) := by
  let : TensorProduct.CompatibleSMul T R K D :=
    IsLocalization.tensorProduct_compatibleSMul M R K D
  let : Algebra.IsFiniteSplit K (K ⊗[R] D) := hSplit
  exact Algebra.IsFiniteSplit.of_algEquiv (Algebra.TensorProduct.equivOfCompatibleSMul T R K K D)

end AnabelianGeometry.WeightFiltration
