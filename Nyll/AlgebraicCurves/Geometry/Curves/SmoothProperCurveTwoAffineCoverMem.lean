/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison

/-! # Ordering two affine charts around a point -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve

theorem exists_twoAffineOpenCover_mem_of_isAlgClosed
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c] (P : C) :
    ∃ 𝒱 : C.TwoAffineOpenCover, P ∈ 𝒱.U0 := by
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
  obtain ⟨V⟩ := exists_twoAffineOpenCover_of_field k c
  have covered : P ∈ V.U0 ⊔ V.U1 := by rw [V.sup_eq_top]; trivial
  rcases TopologicalSpace.Opens.mem_sup.mp covered with left | right
  · exact ⟨V, left⟩
  · exact ⟨⟨V.U1, V.U0, V.isAffineOpen_U1, V.isAffineOpen_U0,
      (sup_comm _ _).trans V.sup_eq_top, by rw [inf_comm]; exact V.isAffineOpen_inf⟩, right⟩

end AlgebraicGeometry.SmoothProperCurve
