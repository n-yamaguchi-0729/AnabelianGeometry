/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.IsoAppEqIsFrameOn

/-! # Matching frames on an open cover

On each double overlap the prescribed maps have the same value on
the later frame. Evaluation there detects equality.
-/

@[expose] public section

open CategoryTheory
open AlgebraicCurves.Geometry.Sheaves.Proofs.FrameIso.AlgebraicGeometry.FrameTorsorGlue
  (frameEval theta ihomEval_theta)

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem exists_iso_of_cover_transitions
    {X : Scheme.{u}} {ι : Type u} (r : ι → ι → Prop)
    (total : ∀ i j, r i j ∨ i = j ∨ r j i)
    (T : ι → X.Opens) (hT : ⨆ k, T k = ⊤)
    {L L' : X.Modules} (s : ∀ k, Γ(L, T k)) (s' : ∀ k, Γ(L', T k))
    (hs : ∀ k, IsFrameOn (s k) (T k)) (hs' : ∀ k, IsFrameOn (s' k) (T
      k))
    (h : ∀ (i j : ι), r i j → ∃ g : Γ(X, T i ⊓ T j),
      HSMul.hSMul g (L.presheaf.map (homOfLE (inf_le_left : T i ⊓ T j ≤ T i)).op (s i)) =
          L.presheaf.map (homOfLE (inf_le_right : T i ⊓ T j ≤ T j)).op (s j) ∧
        HSMul.hSMul g (L'.presheaf.map (homOfLE (inf_le_left : T i ⊓ T j ≤ T i)).op (s' i)) =
          L'.presheaf.map (homOfLE (inf_le_right : T i ⊓ T j ≤ T j)).op (s' j)) :
    ∃ e : L ≅ L', ∀ k, e.hom.app (T k) (s k) = s' k := by
  let H := (ihom L).obj L'
  let t (i : ι) : Γ(H, T i) := theta (s i) (hs i) (s' i)
  have ev (i : ι) {W : X.Opens} (a : W ≤ T i) :
      ihomEval L L' W (L.presheaf.map (homOfLE a).op (s i))
        (H.presheaf.map (homOfLE a).op (t i)) = L'.presheaf.map (homOfLE a).op (s' i) :=
    (map_ihomEval (homOfLE a) _ (t i)).symm.trans
      (congrArg (L'.presheaf.map (homOfLE a).op) (ihomEval_theta (s i) (hs i) (s' i)))
  have ordered (i j : ι) (lt : r i j) :
      H.presheaf.map (homOfLE (inf_le_left : T i ⊓ T j ≤ T i)).op (t i) =
      H.presheaf.map (homOfLE (inf_le_right : T i ⊓ T j ≤ T j)).op (t j) := by
    let a : T i ⊓ T j ≤ T i := inf_le_left
    let b : T i ⊓ T j ≤ T j := inf_le_right
    obtain ⟨g, hg, hg'⟩ := h i j lt
    apply (frameEval _ (((hs j).map (homOfLE b)).mono b) L').injective
    change ihomEval L L' _ (L.presheaf.map (homOfLE b).op (s j)) _ =
      ihomEval L L' _ (L.presheaf.map (homOfLE b).op (s j)) _
    rw [ev j b, ← hg, ihomEval_smul_left, ev i a]
    exact hg'
  have matchOn : TopCat.Presheaf.IsCompatible H.presheaf T t := by
    intro i j
    rcases total i j with lt | eq | gt
    · exact ordered i j lt
    · subst j
      rfl
    · have swap (U : X.Opens) (a : U ≤ T i) (b : U ≤ T j) :
          H.presheaf.map (homOfLE a).op (t i) = H.presheaf.map (homOfLE b).op (t j) := by
        have e := congrArg (H.presheaf.map (homOfLE (le_inf b a)).op) (ordered j i gt).symm
        simp only [← ConcreteCategory.comp_apply, ← H.presheaf.map_comp] at e
        exact e
      exact swap _ inf_le_left inf_le_right
  let G : TopCat.Sheaf Ab X.carrier := ⟨H.presheaf, H.isSheaf⟩
  obtain ⟨u, hu, _⟩ := G.existsUnique_gluing' T ⊤ (fun _ => homOfLE le_top) hT.ge t matchOn
  let f := ihomGlobalSectionsEquiv L L' u
  have acts (i : ι) : f.app (T i) (s i) = s' i := by
    have e : H.presheaf.map (homOfLE le_top).op u = t i := hu i
    refine (ihomGlobalSectionsEquiv_app_apply (M := L) (N := L') u (T i) (s i)).trans ?_
    exact (congrArg (ihomEval L L' (T i) (s i)) e).trans (ihomEval_theta (s i) (hs i) (s' i))
  have : IsIso f := isIso_of_isFrameOn_of_iSup_eq_top f T hT s s' hs hs' acts
  exact ⟨asIso f, acts⟩

theorem exists_iso_app_eq_of_iSup_eq_top_of_forall_smul_eq
    {X : Scheme.{u}} {ι : Type u} [LinearOrder ι] (T : ι → X.Opens) (hT : ⨆ k, T k = ⊤)
    {L L' : X.Modules} (s : ∀ k, Γ(L, T k)) (s' : ∀ k, Γ(L', T k))
    (hs : ∀ k, IsFrameOn (s k) (T k)) (hs' : ∀ k, IsFrameOn (s' k) (T
      k))
    (h : ∀ (i j : ι), i < j → ∀ g : Γ(X, T i ⊓ T j),
      HSMul.hSMul g (L.presheaf.map (homOfLE (inf_le_left : T i ⊓ T j ≤ T i)).op (s i)) =
          L.presheaf.map (homOfLE (inf_le_right : T i ⊓ T j ≤ T j)).op (s j) →
        HSMul.hSMul g (L'.presheaf.map (homOfLE (inf_le_left : T i ⊓ T j ≤ T i)).op (s' i)) =
          L'.presheaf.map (homOfLE (inf_le_right : T i ⊓ T j ≤ T j)).op (s' j)) :
    ∃ e : L ≅ L', ∀ k, e.hom.app (T k) (s k) = s' k := by
  refine exists_iso_of_cover_transitions (· < ·) lt_trichotomy T hT s s' hs hs' ?_
  intro i j hij
  obtain ⟨g, hg⟩ := ((hs i).bijective (W := T i ⊓ T j) inf_le_left inf_le_left).surjective
    (L.presheaf.map (homOfLE (inf_le_right : T i ⊓ T j ≤ T j)).op (s j))
  exact ⟨g, hg, h i j hij g hg⟩

end AlgebraicGeometry.Scheme.Modules
