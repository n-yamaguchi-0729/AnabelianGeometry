/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
import Nyll.SchemeTheory.Modules.Frames.IsoAppEqIsFrameOn
import Mathlib.Tactic.Choose

/-! # A local lift of a line bundle generator is itself a generator -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicCurves.Geometry.Sheaves.Proofs.FrameIso.AlgebraicGeometry.FrameTorsorGlue
  (map_le_refl isUnit_of_isFrameOn_smul)
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (isFrameOn_unit_smul)

private theorem frame_of_frame_image {X : Scheme.{u}} {L N : X.Modules}
    (φ : L ⟶ N) {W : X.Opens} {p : Γ(L, W)} (hp : IsFrameOn p W)
    (t : Γ(L, W)) (ht : IsFrameOn (φ.app W t) W) : IsFrameOn t W := by
  obtain ⟨a, ha, _⟩ := hp.existsUnique le_rfl le_rfl t
  obtain ⟨b, hb, _⟩ := ht.existsUnique le_rfl le_rfl (φ.app W p)
  rw [map_le_refl] at ha hb
  have fixed : (a * b) • φ.app W t = φ.app W t := by
    rw [mul_smul, hb, ← φ.app_smul, ha]
  have unit := isUnit_of_isFrameOn_smul ht (u := a * b) (by rw [fixed]; exact ht)
  rw [← ha]
  exact isFrameOn_unit_smul hp a (isUnit_of_mul_isUnit_left unit)

theorem IsInvertible.isIso_of_locallySurjective
    {X : Scheme.{u}} {L L' : X.Modules} (hL : IsInvertible L)
    (hL' : IsInvertible L') (φ : L ⟶ L')
    (hφ : ∀ (U : X.Opens) (s : Γ(L', U)), ∀ x ∈ U, ∃ (V : X.Opens) (i : V ≤ U),
      x ∈ V ∧ L'.presheaf.map (homOfLE i).op s ∈ Set.range (φ.app V)) : IsIso φ := by
  have frames (x : X) : ∃ (V : X.Opens) (t : Γ(L, V)),
      x ∈ V ∧ IsFrameOn t V ∧ IsFrameOn (φ.app V t) V := by
    obtain ⟨U, p, q, hx, hp, hq⟩ := hL.commonFrames hL' x
    obtain ⟨V, i, hv, t, ht⟩ := hφ U q x hx
    have image : IsFrameOn (φ.app V t) V := by
      rw [ht]
      exact (hq.map (homOfLE i)).mono i
    exact ⟨V, t, hv, frame_of_frame_image φ ((hp.map (homOfLE i)).mono i) t image, image⟩
  choose V t cover source target using frames
  exact isIso_of_isFrameOn_of_iSup_eq_top φ V
    (top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, cover x⟩)
    t (fun x => φ.app (V x) (t x)) source target (fun _ => rfl)

end AlgebraicGeometry.Scheme.Modules
