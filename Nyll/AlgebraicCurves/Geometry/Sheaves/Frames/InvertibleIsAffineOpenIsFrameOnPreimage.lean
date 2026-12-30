/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Simps.Basic
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization

public import Nyll.SchemeTheory.Descent.SectionDirectLimit

/-! # Affine frame covers on a stage of a filtered system -/

@[expose] public section

universe u

open AlgebraicGeometry.LimitDescent
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

open AlgebraicGeometry.Scheme.SectionDirectLimit

private theorem neighbourhood {Y : Scheme.{u}} {L : Y.Modules} (h : IsInvertible L) (x : Y) :
    ∃ W : Y.Opens, x ∈ W ∧ IsAffineOpen W ∧ ∃ t : Γ(L, W), IsFrameOn t W := by
  obtain ⟨V, t, hx, frame⟩ := h.exists_isFrameOn x
  obtain ⟨W, aff, mem, sub⟩ := exists_isAffineOpen_mem_and_subset hx
  exact ⟨W, mem, aff, _, (frame.map (homOfLE sub)).mono sub⟩

theorem exists_isAffineOpen_isFrameOn_preimage_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX]
      [QuasiSeparated fX]
    (𝓛 : (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).Modules) (h𝓛 :
      Scheme.Modules.IsInvertible 𝓛) :
    ∃ (j : ι) (hij : i ≤ j) (n : ℕ) (W : ULift.{u} (Fin n) → (Limits.pullback fX (Spec.map
      (CommRingCat.ofHom (φ i j hij)))).Opens),
      (∀ k, IsAffineOpen (W k)) ∧
      ∀ (c : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶ Limits.pullback fX (Spec.map
        (CommRingCat.ofHom (φ i j hij)))),
        c ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.fst
          fX (Spec.map (CommRingCat.ofHom (g i))) →
        c ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) = Limits.pullback.snd
          fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom (g j)) →
        (⨆ k, c ⁻¹ᵁ W k) = ⊤ ∧
        ∃ s : ∀ k, Γ(𝓛, c ⁻¹ᵁ W k), ∀ k, Scheme.Modules.IsFrameOn (s k) (c ⁻¹ᵁ W k) := by
  classical
  let D := specDiagram φ
  let B := specCone φ g hR
  let diagram := bcDiagram D (op i) (Over.mk fX)
  let cone := bcCone D B (op i) (Over.mk fX)
  let limit := isLimitBcCone D B (op i) (Over.mk fX) (isLimitSpecCone φ g hR)
  have transitions : ∀ {a b : Over (op i)} (f : a ⟶ b), IsAffineHom (diagram.map f) :=
    fun f => isAffineHom_bcDiagram_map D (op i) (Over.mk fX) f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace fX
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated fX
  have compact : ∀ j, CompactSpace (diagram.obj j) :=
    @compactSpace_bcDiagram_obj _ _ D (op i) (Over.mk fX) inferInstance
      ‹CompactSpace X›
  have separated : ∀ j, QuasiSeparatedSpace (diagram.obj j) :=
    @quasiSeparatedSpace_bcDiagram_obj _ _ D (op i) (Over.mk fX) inferInstance
      ‹QuasiSeparatedSpace X›
  choose W mem aff frames using neighbourhood h𝓛
  have covers : IsOpenCover W :=
    IsOpenCover.mk (top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨x, mem x⟩)
  obtain ⟨j, points, V, cover, lift⟩ :=
    Scheme.exists_isOpenCover_and_isAffine diagram cone limit W covers aff
  let index : ULift.{u} (Fin points.card) ≃ ↥points := Equiv.ulift.trans points.equivFin.symm
  refine ⟨j.left.unop, leOfHom j.hom.unop, points.card, V ∘ index,
    fun k => (lift (index k)).1, fun a fst snd => ?_⟩
  have eq : a = cone.π.app j := Limits.pullback.hom_ext
    (fst.trans (bcπ_fst D B (op i) (Over.mk fX) j).symm)
    (snd.trans (bcπ_snd D B (op i) (Over.mk fX) j).symm)
  subst a
  have key (k : ULift.{u} (Fin points.card)) :
      ∃ t : Γ(𝓛, cone.π.app j ⁻¹ᵁ V (index k)), IsFrameOn t (cone.π.app j ⁻¹ᵁ V (index k)) := by
    erw [← (lift (index k)).2]
    exact frames _
  choose t ht using key
  refine ⟨?_, t, ht⟩
  have full : ⨆ k, V (index k) = ⊤ := (index.surjective.iSup_comp V).trans cover.iSup_eq_top
  exact (cone.π.app j).iSup_preimage_eq_top full

end AlgebraicGeometry.Scheme.Modules.IsInvertible
