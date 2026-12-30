/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec

/-! # Removing the identity base change from the deformation charts -/

public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover

universe u

variable {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K))
  (V : C.TwoAffineOpenCover)

local notation "A" => V.cover c
local notation "B" => deformationCharts K V c
local notation "s" => HomOver.baseChange V c K

private theorem identity_sections_bijective (U : C.Opens) :
    Function.Bijective ((pullback.fst c (specMap K K)).app U).hom := by
  have : IsIso (specMap K K) := by
    rw [show specMap K K = 𝟙 _ from Spec.map_id (.of K)]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

private theorem first_surjective : Function.Surjective (s).map0 := by
  intro a
  obtain ⟨x, hx⟩ := (identity_sections_bijective c V.U0).2 a
  refine ⟨x, ?_⟩
  change ((pullback.fst c (specMap K K)).appLE V.U0 _ le_rfl).hom x = _
  rw [Scheme.Hom.appLE_eq_app]
  exact hx

private theorem second_surjective : Function.Surjective (s).map1 := by
  intro a
  obtain ⟨x, hx⟩ := (identity_sections_bijective c V.U1).2 a
  refine ⟨x, ?_⟩
  change ((pullback.fst c (specMap K K)).appLE V.U1 _ le_rfl).hom x = _
  rw [Scheme.Hom.appLE_eq_app]
  exact hx

private theorem overlap_injective : Function.Injective (s).map01 := by
  intro x y h
  rw [baseChange_map01_apply, baseChange_map01_apply] at h
  exact (identity_sections_bijective c (V.U0 ⊓ V.U1)).1 h

/-- Detect a Čech coboundary before the identity base change. -/
theorem identity_cover_boundary_iff (t : (A).A01) :
    (∃ a b, (B).ρ1 b - (B).ρ0 a = (s).map01 t) ↔ ∃ a b, (A).ρ1 b - (A).ρ0 a = t := by
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨x, rfl⟩ := first_surjective c V a
    obtain ⟨y, rfl⟩ := second_surjective c V b
    refine ⟨x, y, overlap_injective c V ?_⟩
    rw [map_sub, HomOver.map01_ρ1, HomOver.map01_ρ0, h]
  · rintro ⟨a, b, rfl⟩
    exact ⟨(s).map0 a, (s).map1 b, by rw [map_sub, HomOver.map01_ρ1, HomOver.map01_ρ0]⟩

end AlgebraicGeometry.RelPicard
