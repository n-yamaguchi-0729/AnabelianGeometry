/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.IsClosedImmersionFgSubalgebraClosedImmersionPullbackMap
public import Mathlib.AlgebraicGeometry.Morphisms.Constructors
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Diagonal

/-! # Separatedness descends to a finite coefficient ring -/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- Test a property of the structure morphism by mapping to the
terminal object in the slice, before changing the base. -/
public theorem overTerminal_property_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {B T : Scheme.{u}} (b : T ⟶ B) (Z : Over B) :
    P ((Over.pullback b).map (Over.homMk Z.hom : Z ⟶ Over.mk (𝟙 B))).left ↔
      P (pullback.snd Z.hom b) := by
  let a : Z ⟶ Over.mk (𝟙 B) := Over.homMk Z.hom
  exact (MorphismProperty.cancel_right_of_respectsIso P ((Over.pullback b).map a).left
    (pullback.snd (𝟙 B) b)).symm.trans (iff_of_eq (congrArg (fun k => P k)
      (overPullback_map_left_snd b a)))

public theorem IsSeparated.exists_fg_subalgebra_of_isSeparated_pullback_snd
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [QuasiSeparated f]
    [IsSeparated (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      IsSeparated (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))) := by
  let Y := Over.mk f
  let Z := Over.mk (𝟙 (Spec (.of A₀)))
  let a : Y ⟶ Z := Over.homMk f
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated f
  have : CompactSpace Z.left := inferInstanceAs (CompactSpace (Spec (.of A₀)))
  have : QuasiSeparatedSpace Z.left := inferInstanceAs (QuasiSeparatedSpace (Spec (.of A₀)))
  let b := SubalgebraStages.specHomTop (A₀ := A₀) (A := A)
  have limit := (overTerminal_property_iff @IsSeparated b Y).mpr
    (inferInstanceAs (IsSeparated (pullback.snd f b)))
  obtain ⟨T, fg, sub, sep⟩ := FGSubalgebra.descend_property (R := A₀) (A := A)
    @IsSeparated @QuasiCompact a (inferInstanceAs (QuasiCompact f)) limit s
    (fun i U V n cu su cv sv _ separated =>
      exists_isSeparated_baseChange_of_isLimit (FGSubalgebra.specDiagram A₀ A)
        (FGSubalgebra.specCone A₀ A) i U V n (FGSubalgebra.nonempty_isLimit_specCone A₀ A).some)
  exact ⟨T, fg, sub, (overTerminal_property_iff @IsSeparated
    (Spec.map (CommRingCat.ofHom (algebraMap A₀ T))) Y).mp sep⟩

end AlgebraicGeometry
