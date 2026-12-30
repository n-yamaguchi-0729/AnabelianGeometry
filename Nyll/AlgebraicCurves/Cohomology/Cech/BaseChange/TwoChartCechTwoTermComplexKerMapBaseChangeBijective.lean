/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.TwoChartCechMumfordBijectiveKerMapBaseChange
public import Mathlib.Algebra.Module.FinitePresentation
import Nyll.SchemeTheory.HomologicalAlgebra.ModuleTwoTermComplexKerMapBaseChangeBijective

/-! # From the projective Mumford presentation to a finite free model -/

@[expose] public section

universe u

namespace TwoChartCech

open Mumford in
theorem exists_twoTermComplex_kerMapBaseChange_bijective
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1] (d : C0 →ₗ[R] C1)
    [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)] :
    ∃ (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (ι0 : G.C0 →ₗ[R] C0) (ι1 : G.C1 →ₗ[R] C1)
      (comm : d ∘ₗ ι0 = ι1 ∘ₗ G.d),
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (TwoChartCech.kerMapBaseChange G.d d ι0 ι1 comm A) := by
  have : Module.Finite R (K0 d) := finite_K0 d
  have : Module.Projective R (K0 d) := projective_K0 d
  exact exists_free_kernel_model (dK d) d (ι0 d) (ι1 d) (Mumford.comm d)
    (bijective_kerMapBaseChange d)

end TwoChartCech
