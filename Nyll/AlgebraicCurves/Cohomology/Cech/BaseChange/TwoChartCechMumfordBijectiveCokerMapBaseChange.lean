/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.TwoChartCechGrothendieckComplex

/-! # Comparison on cokernels for the Mumford presentation -/

@[expose] public section

universe u

namespace TwoChartCech.Mumford

open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs in
open TwoChartCech_GrothendieckComplex_nonempty_of_isLocalRing.TwoChartCech.Truncation in
theorem bijective_cokerMapBaseChange
    {R : Type u} [CommRing R]
    {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    (d : C0 →ₗ[R] C1) [Module.Finite R (C1 ⧸ LinearMap.range d)]
    (A : Type u) [CommRing A] [Algebra R A] :
    Function.Bijective
      (TwoChartCech.cokerMapBaseChange (TwoChartCech.Mumford.dK d) d (TwoChartCech.Mumford.ι0 d)
        (TwoChartCech.Mumford.ι1 d) (TwoChartCech.Mumford.comm d) A) :=
  ⟨cokerMap_injective d A, cokerMap_surjective d A⟩

end TwoChartCech.Mumford
