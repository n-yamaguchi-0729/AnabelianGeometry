/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Modules.IsoAppEqISupEqTop
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections
public import Nyll.SchemeTheory.Descent.TensorProductDirectLimit

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackIsoInvertible
import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback
import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
import StacksFrontier.AlgebraicGeometry.ModuleLimits.InvertibleUnconditional

/-! # Descent of isomorphisms of lines to a common stage -/

@[expose] public section
universe u

open AlgebraicGeometry.LimitDescent

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- Restriction to an overlap with the target open written as an intersection. -/
noncomputable def Hom.appInf {Y : Scheme.{u}} (π : Y ⟶ X) (V W : X.Opens) :
    Γ(X, V ⊓ W) ⟶ Γ(Y, π ⁻¹ᵁ V ⊓ π ⁻¹ᵁ W) :=
  π.appLE (V ⊓ W) _ le_rfl

theorem Hom.preimage_mono_inf {Y : Scheme.{u}} (π : Y ⟶ X) {W' V W : X.Opens}
    (h : W' ≤ V ⊓ W) : π ⁻¹ᵁ W' ≤ π ⁻¹ᵁ V ⊓ π ⁻¹ᵁ W :=
  le_inf (π.preimage_mono (h.trans inf_le_left)) (π.preimage_mono (h.trans inf_le_right))

namespace Modules

/-- Read the second generator in the coordinates given by the first. -/
noncomputable def IsFrameOn.trans {L : X.Modules} {ι : Type*} {U : ι → X.Opens}
    {s : ∀ k, Γ(L, U k)} (hs : ∀ k, IsFrameOn (s k) (U k)) (i j : ι) : Γ(X, U i ⊓ U j) :=
  ((hs i).parametrization (W := U i ⊓ U j) inf_le_left inf_le_left).symm
    (L.presheaf.map (homOfLE inf_le_right).op (s j))

open _root_.AlgebraicGeometry.Scheme.SectionDirectLimit

theorem exists_nonempty_iso_pullback_of_nonempty_iso_pullback_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX]
      [QuasiSeparated fX]
    (𝓛₁ 𝓛₂ : X.Modules) (h₁ : Scheme.Modules.IsInvertible 𝓛₁) (h₂ : Scheme.Modules.IsInvertible 𝓛₂)
    (hiso : Nonempty
      ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))))).obj
        𝓛₁ ≅
       (Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))))).obj
         𝓛₂)) :
    ∃ (j : ι) (hij : i ≤ j), Nonempty
      ((Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j
        hij))))).obj 𝓛₁ ≅
       (Scheme.Modules.pullback (Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j
         hij))))).obj 𝓛₂) := by
  let D := specDiagram φ
  let B := specCone φ g hR
  let diagram := bcDiagram D (op i) (Over.mk fX)
  let cone := bcCone D B (op i) (Over.mk fX)
  let limit := isLimitBcCone D B (op i) (Over.mk fX) (isLimitSpecCone φ g hR)
  have transitions : ∀ {a b : Over (op i)} (f : a ⟶ b), IsAffineHom (diagram.map f) :=
    fun f => isAffineHom_bcDiagram_map D (op i) (Over.mk fX) f
  have cp : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace fX
  have qs : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated fX
  have compact : ∀ j, CompactSpace (diagram.obj j) :=
    @compactSpace_bcDiagram_obj _ _ D (op i) (Over.mk fX) inferInstance cp
  have separated : ∀ j, QuasiSeparatedSpace (diagram.obj j) :=
    @quasiSeparatedSpace_bcDiagram_obj _ _ D (op i) (Over.mk fX) inferInstance qs
  let base : Over (op i) := Over.mk (𝟙 (op i))
  let p : diagram.obj base ⟶ X := Limits.pullback.fst fX (D.map base.hom)
  let comparison (M : X.Modules) := pullbackAlongFactorizationIso _ _ p
    (bcπ_fst D B (op i) (Over.mk fX) base) M
  obtain ⟨e⟩ := hiso
  obtain ⟨j, u, ⟨v⟩⟩ := Stacks.AlgebraicGeometry.ModuleLimits.exists_iso_pullback_of_isLimit
    diagram cone limit base _ _
    (Stacks.ModuleDescent.isFinitePresentation_of_isInvertible _ _ (h₁.pullback p).stacksLine)
    (Stacks.ModuleDescent.isFinitePresentation_of_isInvertible _ _ (h₂.pullback p).stacksLine)
    ⟨(comparison 𝓛₁).symm ≪≫ e ≪≫ comparison 𝓛₂⟩
  let atStage (M : X.Modules) := pullbackAlongFactorizationIso _ (diagram.map u) p
    (bcMap_fst D (op i) (Over.mk fX) u) M
  exact ⟨j.left.unop, leOfHom j.hom.unop, ⟨atStage 𝓛₁ ≪≫ v ≪≫ (atStage 𝓛₂).symm⟩⟩

end Modules
end AlgebraicGeometry.Scheme
