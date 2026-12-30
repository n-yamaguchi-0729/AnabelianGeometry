/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.FrameBridge
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import Nyll.SchemeTheory.Modules.Frames.ProjectivePresentationFromFrames

import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
import Mathlib.Tactic.Choose

/-! # Finite presentations from affine global frames -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

open TopologicalSpace
open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (isFrameOn_of_res isFrameOn_unit_smul)

private theorem globalFrameNear {X : Scheme.{u}} [IsAffine X] {M : X.Modules}
    (h : IsInvertible M) (x : X) :
    ∃ (V : X.Opens) (s : Γ(M, ⊤)), x ∈ V ∧ IsFrameOn s V := by
  obtain ⟨U, t, hx, frame⟩ := h.exists_isFrameOn x
  obtain ⟨g, sub, atX⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨x, hx⟩ (Set.mem_univ x)
  let v := M.presheaf.map (homOfLE sub).op t
  have basis : IsFrameOn v (X.basicOpen g) := (frame.map (homOfLE sub)).mono sub
  obtain ⟨n, s, eq⟩ := (isLocalization_basicOpen_of_locallyTrivial M h.exists_trivialization
    ⟨⊤, isAffineOpen_top X⟩ g).1 v
  refine ⟨X.basicOpen g, s, atX, isFrameOn_of_res (X.basicOpen_le g) ?_⟩
  change IsFrameOn (M.presheaf.map (homOfLE (X.basicOpen_le g)).op s) _
  rw [eq]
  apply isFrameOn_unit_smul basis
  rw [map_pow]
  exact (RingedSpace.isUnit_res_basicOpen _ g).pow n

theorem FiniteBySections.of_isFinite {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsFinite f] (M : X.Modules) (hM : IsInvertible M) :
    FiniteBySections M f := by
  classical
  have : IsAffine X := isAffine_of_isAffineHom f
  choose U s mem basis using globalFrameNear hM
  obtain ⟨t, cover⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, mem x⟩)
  let W : Option ↥t → X.Opens := fun o => Option.elim o ⊥ (fun i => U i.val)
  let sectionAt : Option ↥t → Γ(M, ⊤) := fun o => Option.elim o 0 (fun i => s i.val)
  have frames (i) : IsFrameOn (sectionAt i) (W i) := by
    cases i with
    | some j => exact basis j.val
    | none =>
      have empty := IsFrameOn.of_iSup (s := sectionAt none) (fun _ : Empty => (⊥ : X.Opens))
        (fun j => j.elim)
      exact empty.mono bot_le
  let e : Option ↥t ≃ Fin (t.card + 1) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_option, Fintype.card_coe])
  have full : iSup (W ∘ e.symm) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ x))
    refine Opens.mem_iSup.mpr ⟨e (some ⟨y, hy⟩), ?_⟩
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact hxy
  obtain ⟨P, _, _⟩ := exists_projPresentation_of_iSup_eq_top f M t.card
    (sectionAt ∘ e.symm) (W ∘ e.symm) full (fun i _ h => (frames (e.symm i)).bijective le_top h)
  have : IsFinite (P.toProj ≫ ProjSpace.π R t.card) := by rw [P.toProj_π]; infer_instance
  exact ⟨t.card, P, IsFinite.of_comp P.toProj (ProjSpace.π R t.card)⟩

end AlgebraicGeometry.Scheme.Modules
