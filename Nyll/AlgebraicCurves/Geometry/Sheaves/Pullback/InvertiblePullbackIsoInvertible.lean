/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Descent.AlgebraDirectLimit
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Descent.GlueOfCocycle
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.PullbackGlueOfCocycleIso
public import Nyll.SchemeTheory.Modules.IsoAppEqISupEqTop
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Descent.InvertibleGlueOfCocycle
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Descent.UnitCocycleComapEqIsDirectLimit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleIsAffineOpenIsFrameOnPreimage

public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleModuleFrameCriterion
import StacksFrontier.AlgebraicGeometry.ModuleLimits.InvertibleUnconditional
import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Basic

/-! # Spreading out a line bundle over a filtered ring colimit

Apply Tag 0B8W to the diagram of schemes indexed by the tail above the
original base. Uniqueness of arrows into a pullback identifies its cone
projection with every comparison in the statement.
-/

@[expose] public section

universe u

open AlgebraicGeometry.LimitDescent

open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.SheafOfModules.TensorStalkRingedSpace

namespace AlgebraicGeometry.Scheme.Modules

theorem isInvertible_iff_tensorInvertible {X : Scheme.{u}} (L : X.Modules) :
    IsInvertible L ↔ AlgebraicGeometry.SheafOfModules.IsInvertible
      X.sheaf.obj X.ringCatSheaf.property L := by
  constructor
  · exact IsInvertible.stacksLine
  · intro h
    have hTensor := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry
      X.toRingedSpace.presheaf (structureSheafRing X.toRingedSpace).property L).2 h
    have : ∀ x : X.toRingedSpace.carrier, IsLocalRing (ringStalk X.toRingedSpace x) :=
      fun x => X.isLocalRing x
    apply isInvertible_of_forall_exists_isFrameOn
    intro x
    obtain ⟨W, hx, a, gen⟩ := Stacks.SheafOfModules.exists_bijective_smul_of_isInvertible
      (X := X.toRingedSpace) L x
    exact ⟨W, a, hx, fun V hV _ => gen V hV⟩

open _root_.AlgebraicGeometry.Scheme.SectionDirectLimit

theorem exists_isInvertible_nonempty_pullback_iso_of_isInvertible_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirected ι (· ≤ ·)]
    {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
    [DirectedSystem G fun i j h => ⇑(φ i j h)]
    {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
    (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))
    (i : ι) {X : Scheme.{u}} (fX : X ⟶ Spec (CommRingCat.of (G i))) [QuasiCompact fX]
      [QuasiSeparated fX]
    (𝓛 : (Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i)))).Modules) (h𝓛 :
      Scheme.Modules.IsInvertible 𝓛) :
    ∃ (j : ι) (hij : i ≤ j) (𝓛j : (Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j
      hij)))).Modules),
      Scheme.Modules.IsInvertible 𝓛j ∧
      ∀ cX : Limits.pullback fX (Spec.map (CommRingCat.ofHom (g i))) ⟶
          Limits.pullback fX (Spec.map (CommRingCat.ofHom (φ i j hij))),
        cX ≫ Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.fst fX (Spec.map (CommRingCat.ofHom (g i))) →
        cX ≫ Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (φ i j hij))) =
          Limits.pullback.snd fX (Spec.map (CommRingCat.ofHom (g i))) ≫ Spec.map (CommRingCat.ofHom
            (g j)) →
        Nonempty ((Scheme.Modules.pullback cX).obj 𝓛j ≅ 𝓛) := by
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
    @compactSpace_bcDiagram_obj _ _ D (op i) (Over.mk fX) inferInstance ‹CompactSpace X›
  have separated : ∀ j, QuasiSeparatedSpace (diagram.obj j) :=
    @quasiSeparatedSpace_bcDiagram_obj _ _ D (op i) (Over.mk fX) inferInstance
      ‹QuasiSeparatedSpace X›
  obtain ⟨j, L, line, ⟨e⟩⟩ :=
    Stacks.AlgebraicGeometry.ModuleLimits.exists_isInvertible_pullback_iso_of_isLimit
      diagram cone limit 𝓛 h𝓛.stacksLine
  refine ⟨j.left.unop, leOfHom j.hom.unop, L, (isInvertible_iff_tensorInvertible _).mpr line, ?_⟩
  intro a left right
  have eq : a = cone.π.app j := Limits.pullback.hom_ext
    (left.trans (bcπ_fst D B (op i) (Over.mk fX) j).symm)
    (right.trans (bcπ_snd D B (op i) (Over.mk fX) j).symm)
  exact ⟨(pullbackCongr eq).app L ≪≫ e.symm⟩

end AlgebraicGeometry.Scheme.Modules
