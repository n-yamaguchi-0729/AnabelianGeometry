/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.SchemeTheory.Modules.Tensor.TensorWithFrame
public import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality

/-! # Frames on a quotient of two invertible modules -/

public section

universe u

open CategoryTheory MonoidalCategory
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (map_le_refl)

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L M N : X.Modules} {U V : X.Opens}

/-- A pure tensor of a section and a frame is a frame only if its first factor is. -/
theorem isFrameOn_of_tensor_frame {a : Γ(M, U)} {s : Γ(L, U)}
    (hs : IsFrameOn s U) (ha : IsFrameOn (tensorSections a s) U) : IsFrameOn a U := by
  intro W i j
  let g := fun m : Γ(M, W) => tensorSections m (L.presheaf.map (homOfLE i).op s)
  let f := fun z : Γ(X, W) => z • M.presheaf.map (homOfLE i).op a
  have hg : Function.Bijective g := hs.bijective_tensorSections M i j
  apply (Function.Bijective.of_comp_iff' hg f).mp
  have eq : g ∘ f = fun z : Γ(X, W) =>
      z • (M ⊗ L).presheaf.map (homOfLE i).op (tensorSections a s) := by
    funext z
    rw [map_homOfLE_tensorSections]
    exact tensorSections_smul_left z _ _
  rw [eq]
  exact ha i j

private theorem divide_frame (e : N ≅ M ⊗ L) {s : Γ(L, U)} {u : Γ(N, U)}
    (hs : IsFrameOn s U) (hu : IsFrameOn u U) :
    ∃ a : Γ(M, U), IsFrameOn a U ∧ tensorSections a s = e.hom.app U u := by
  obtain ⟨a, ha⟩ := (hs.bijective_tensorSections M le_rfl le_rfl).2 (e.hom.app U u)
  change tensorSections a (L.presheaf.map (homOfLE (le_refl U)).op s) = _ at ha
  rw [map_le_refl] at ha
  refine ⟨a, isFrameOn_of_tensor_frame hs ?_, ha⟩
  rw [ha]
  exact hu.map_iso e

/-- Divide two given frames on both charts. The transition of the quotient
is read off on the intersection without making any choices of units. -/
theorem exists_frames_of_transition_ratio (e : N ≅ M ⊗ L)
    {s : Γ(L, U)} {t : Γ(L, V)} {u : Γ(N, U)} {v : Γ(N, V)}
    (hs : IsFrameOn s U) (ht : IsFrameOn t V) (hu : IsFrameOn u U) (hv : IsFrameOn v V)
    (r q : Γ(X, U ⊓ V))
    (hL : L.presheaf.map (homOfLE inf_le_right).op t =
      r • L.presheaf.map (homOfLE inf_le_left).op s)
    (hN : N.presheaf.map (homOfLE inf_le_right).op v =
      (q * r) • N.presheaf.map (homOfLE inf_le_left).op u) :
    ∃ (a : Γ(M, U)) (b : Γ(M, V)), IsFrameOn a U ∧ IsFrameOn b V ∧
      M.presheaf.map (homOfLE inf_le_right).op b =
        q • M.presheaf.map (homOfLE inf_le_left).op a := by
  obtain ⟨a, ha, ea⟩ := divide_frame e hs hu
  obtain ⟨b, hb, eb⟩ := divide_frame e ht hv
  refine ⟨a, b, ha, hb, ?_⟩
  apply ht.injective_tensorSections M inf_le_right inf_le_right
  have natural {W : X.Opens} (i : U ⊓ V ≤ W) (z : Γ(N, W)) :
      (M ⊗ L).presheaf.map (homOfLE i).op (e.hom.app W z) =
      e.hom.app (U ⊓ V) (N.presheaf.map (homOfLE i).op z) :=
    (PresheafOfModules.naturality_apply e.hom.val (homOfLE i).op z).symm
  dsimp only
  rw [← map_homOfLE_tensorSections, eb, natural, hN, Hom.app_smul, ← natural, ← ea,
    map_homOfLE_tensorSections, hL, tensorSections_smul_pair]

end AlgebraicGeometry.Scheme.Modules
