/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Tower
public import Nyll.SchemeTheory.Descent.FgSubalgebraPullbackFinitePresentation
public import Nyll.SchemeTheory.Descent.IsSeparatedFgSubalgebra
public import Nyll.SchemeTheory.Descent.IsProperFgSubalgebraProperPullbackSnd
public import Nyll.SchemeTheory.Descent.SmoothFgSubalgebraSmoothPullbackSnd
import Nyll.SchemeTheory.Descent.FGSubalgebra
import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Flat

import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Limits.EventuallyProperOverLimit
import StacksFrontier.AlgebraicGeometry.Limits.NoetherianApproximation.ProperSmoothFiniteTypeSubring

/-! # Refining models over finite coefficient rings

Each refinement moves forward in the original filtered diagram. Its
transition preserves the first property by base change and the Stacks
descent theorem supplies the second property at that same stage.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace AlgebraicCurves.Geometry.Schemes.Proofs.ProperFlatFinitePresentationDescent.ApproxAux

public lemma iff_of_isPullback {P : MorphismProperty Scheme.{u}} [P.RespectsIso] {X X₁ Y B :
  Scheme.{u}}
    {π : X ⟶ X₁} {g : X ⟶ Y} {f : X₁ ⟶ B} {ι : Y ⟶ B} (sq : IsPullback π g f ι) :
    P (pullback.snd f ι) ↔ P g := by
  exact property_pullback_snd_iff sq

public lemma exists_isPullback_of_fac {X X₁ Y B B' : Scheme.{u}} {π : X ⟶ X₁} {g : X ⟶ Y} {f : X₁ ⟶
  B} {ι
  : Y ⟶ B}
    (sq : IsPullback π g f ι) (κ : B' ⟶ B) (ι' : Y ⟶ B') (hι : ι' ≫ κ = ι) :
    ∃ π' : X ⟶ pullback f κ, IsPullback π' g (pullback.snd f κ) ι' := by
  exact ⟨_, isPullback_pullbackLift_of_comp sq hι⟩

public lemma specMap_algebraMap_comp {T : Type u} [CommRing T] {A : Type u} [CommRing A] [Algebra T
  A]
    (T' : Subalgebra T A) :
    Spec.map (CommRingCat.ofHom (algebraMap ↥T' A)) ≫ Spec.map (CommRingCat.ofHom (algebraMap T
      ↥T')) =
      Spec.map (CommRingCat.ofHom (algebraMap T A)) := by
  exact SubalgebraStages.specLeg_specHom
    (OrderHom.id : Subalgebra T A →o Subalgebra T A) T'

end AlgebraicCurves.Geometry.Schemes.Proofs.ProperFlatFinitePresentationDescent.ApproxAux

namespace AlgebraicGeometry

private theorem refineModel {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (Q P : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange] [P.RespectsIso]
    {X : Scheme.{u}} {g : X ⟶ Spec (.of A)} (hg : P g)
    {s : Finset A} {T : Subalgebra R A} (fg : T.FG) (sub : (↑s : Set A) ⊆ T)
    {Y : Scheme.{u}} {f : Y ⟶ Spec (.of T)} {a : X ⟶ Y}
    (sq : IsPullback a g f (Spec.map (CommRingCat.ofHom (algebraMap T A))))
    (fp : FinitePresentation f) (q : Q f)
    (step : ∀ (i : (FGSubalgebra R A)ᵒᵖ) (Z : Over ((FGSubalgebra.specDiagram R A).obj i)),
      FinitePresentation Z.hom → Q Z.hom →
      P ((Over.pullback ((FGSubalgebra.specCone R A).π.app i)).obj Z).hom →
      ∃ (j : (FGSubalgebra R A)ᵒᵖ) (h : j ⟶ i),
        P ((Over.pullback ((FGSubalgebra.specDiagram R A).map h)).obj Z).hom) :
    ∃ B : Subalgebra R A, B.FG ∧ (↑s : Set A) ⊆ B ∧
      ∃ (W : Scheme.{u}) (b : W ⟶ Spec (.of B)) (p : X ⟶ W),
        Q b ∧ P b ∧ LocallyOfFinitePresentation b ∧
          IsPullback p g b (Spec.map (CommRingCat.ofHom (algebraMap B A))) := by
  let i : (FGSubalgebra R A)ᵒᵖ := op ⟨T, fg⟩
  let Z : Over ((FGSubalgebra.specDiagram R A).obj i) := Over.mk f
  obtain ⟨j, h, stage⟩ := step i Z fp q ((property_pullback_snd_iff (P := P) sq).mpr hg)
  let t := (FGSubalgebra.specDiagram R A).map h
  have square := IsPullback.of_hasPullback f t
  have le : T ≤ j.unop.val := h.unop.le
  exact ⟨j.unop.val, j.unop.property, fun _ hx => le (sub hx), _, pullback.snd f t, _,
    MorphismProperty.of_isPullback (P := Q) square q, stage,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) square fp.1,
    isPullback_pullbackLift_of_comp sq ((FGSubalgebra.specCone R A).w h)⟩

public theorem SeparatedFinitePresentationDescent
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) [IsSeparated g]
    [QuasiCompact g] [LocallyOfFinitePresentation g] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        IsSeparated f₀ ∧ QuasiCompact f₀ ∧ LocallyOfFinitePresentation f₀ ∧
          IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by
  obtain ⟨T, fg, sub, Y, f, a, lfp, qc, qs, sq⟩ :=
    exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation (A₀ := A₀) g s
  have fp : FinitePresentation f := ⟨lfp, qc, qs⟩
  obtain ⟨B, hB, inc, W, b, p, old, new, pres, cart⟩ :=
    refineModel @QuasiCompact @IsSeparated (inferInstanceAs (IsSeparated g)) fg sub sq fp qc (by
      intro i Z fin before after
      have : QuasiCompact Z.hom := fin.2.1
      have : QuasiSeparated Z.hom := fin.2.2
      have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
      have : QuasiSeparatedSpace Z.left := quasiSeparatedSpace_of_quasiSeparated Z.hom
      exact exists_isSeparated_overPullbackObj_of_isLimit (FGSubalgebra.specDiagram A₀ A)
        (FGSubalgebra.specCone A₀ A) (FGSubalgebra.nonempty_isLimit_specCone A₀ A).some i Z)
  exact ⟨B, hB, inc, W, b, p, new, old, pres, cart⟩

public theorem ProperFinitePresentationDescent
    {A₀ : Type u} [CommRing A₀] [IsNoetherianRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) [IsProper g]
    [LocallyOfFinitePresentation g] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        IsProper f₀ ∧ LocallyOfFinitePresentation f₀ ∧
          IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by
  obtain ⟨T, fg, sub, Y, f, a, sep, qc, lfp, sq⟩ :=
    SeparatedFinitePresentationDescent (A₀ := A₀) g s
  have : IsSeparated f := sep
  have fp : FinitePresentation f := ⟨lfp, inferInstance, inferInstance⟩
  obtain ⟨B, hB, inc, W, b, p, old, new, pres, cart⟩ :=
    refineModel @IsSeparated @IsProper (inferInstanceAs (IsProper g)) fg sub sq fp sep (by
      intro i Z fin before after
      exact exists_isProper_overPullbackObj_of_isLimit (FGSubalgebra.specDiagram A₀ A)
        (FGSubalgebra.specCone A₀ A) (FGSubalgebra.nonempty_isLimit_specCone A₀ A).some i Z fin)
  exact ⟨B, hB, inc, W, b, p, new, pres, cart⟩

public theorem ProperFlatFinitePresentationDescent
    {A₀ : Type u} [CommRing A₀] [IsNoetherianRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of A)) [IsProper g] [Flat g]
      [LocallyOfFinitePresentation g]
    (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of ↥T)) (π : X ⟶ X₀),
        IsProper f₀ ∧ Flat f₀ ∧ IsPullback π g f₀
          (Spec.map (CommRingCat.ofHom (algebraMap ↥T A))) := by
  obtain ⟨T, fg, sub, Y, f, a, proper, lfp, sq⟩ :=
    ProperFinitePresentationDescent (A₀ := A₀) g s
  have : IsProper f := proper
  have : MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have fp : FinitePresentation f := ⟨lfp, inferInstance, inferInstance⟩
  obtain ⟨B, hB, inc, W, b, p, old, new, pres, cart⟩ :=
    refineModel @IsProper @Flat (inferInstanceAs (Flat g)) fg sub sq fp proper (by
      intro i Z fin before after
      have : QuasiCompact Z.hom := fin.2.1
      have : QuasiSeparated Z.hom := fin.2.2
      have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
      have : QuasiSeparatedSpace Z.left := quasiSeparatedSpace_of_quasiSeparated Z.hom
      let D := FGSubalgebra.specDiagram A₀ A
      let c := FGSubalgebra.specCone A₀ A
      let V := Over.mk (𝟙 (D.obj i))
      let m : Z ⟶ V := Over.homMk Z.hom
      have : CompactSpace V.left := inferInstanceAs (CompactSpace (D.obj i))
      have : QuasiSeparatedSpace V.left := inferInstanceAs (QuasiSeparatedSpace (D.obj i))
      have : LocallyOfFinitePresentation m.left := fin.1
      have : Flat ((Over.pullback (c.π.app i)).map m).left :=
        (overTerminal_property_iff @Flat (c.π.app i) Z).mpr after
      obtain ⟨j, h, result⟩ := exists_flat_baseChange_of_limitBaseChange D c i Z V m
        (FGSubalgebra.nonempty_isLimit_specCone A₀ A).some
      exact ⟨j, h, (overTerminal_property_iff @Flat (D.map h) Z).mp result⟩)
  exact ⟨B, hB, inc, W, b, p, old, new, cart⟩

public theorem ProperSmoothFinitePresentationDescent
    {A₀ : Type u} [CommRing A₀] [IsNoetherianRing A₀]
    {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of A)) [IsProper g] [Smooth g] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of T)) (π : X ⟶ X₀),
        IsProper f₀ ∧ Smooth f₀ ∧
          IsPullback π g f₀ (Spec.map (CommRingCat.ofHom (algebraMap T A))) := by
  obtain ⟨T, fg, sub, Y, f, a, proper, lfp, sq⟩ :=
    ProperFinitePresentationDescent (A₀ := A₀) g s
  have : IsProper f := proper
  have : MorphismProperty.RespectsIso (@Smooth : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have fp : FinitePresentation f := ⟨lfp, inferInstance, inferInstance⟩
  obtain ⟨B, hB, inc, W, b, p, old, new, pres, cart⟩ :=
    refineModel @IsProper @Smooth (inferInstanceAs (Smooth g)) fg sub sq fp proper (by
      intro i Z fin before after
      have : QuasiCompact Z.hom := fin.2.1
      have : QuasiSeparated Z.hom := fin.2.2
      have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
      have : QuasiSeparatedSpace Z.left := quasiSeparatedSpace_of_quasiSeparated Z.hom
      let D := FGSubalgebra.specDiagram A₀ A
      let c := FGSubalgebra.specCone A₀ A
      let V := Over.mk (𝟙 (D.obj i))
      let m : Z ⟶ V := Over.homMk Z.hom
      have : CompactSpace V.left := inferInstanceAs (CompactSpace (D.obj i))
      have : QuasiSeparatedSpace V.left := inferInstanceAs (QuasiSeparatedSpace (D.obj i))
      have : LocallyOfFinitePresentation m.left := fin.1
      have : Smooth ((Over.pullback (c.π.app i)).map m).left :=
        (overTerminal_property_iff @Smooth (c.π.app i) Z).mpr after
      obtain ⟨j, h, result⟩ := exists_smooth_baseChange_of_smooth_limitBaseChange D c i Z V m
        (FGSubalgebra.nonempty_isLimit_specCone A₀ A).some
      exact ⟨j, h, (overTerminal_property_iff @Smooth (D.map h) Z).mp result⟩)
  exact ⟨B, hB, inc, W, b, p, old, new, cart⟩

end AlgebraicGeometry
