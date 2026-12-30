/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Nyll.SchemeTheory.Modules.Localization.SectionLocalization
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Topology.Sheaves.Module
public import Mathlib.RingTheory.Localization.Finiteness
import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic

/-!
# Affine sections of finite-type quasicoherent modules

Stacks Tag 01PB gives finiteness of the actual section module on any affine
open. Generating sections on a slice site also yield finite sections on
every subordinate affine open by restriction.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

/-- Finite actual generators over an open set give a finite module of
sections over each subordinate affine open. -/
theorem moduleFinite_sections_of_generatingSections_over
    {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    {U W : X.Opens} (hU : IsAffineOpen U) (hUW : U ≤ W)
    (G : (M.over W).GeneratingSections) [G.IsFiniteType] :
    Module.Finite Γ(X, U) Γ(M, U) := by
  let sections := Stacks.AlgebraicGeometry.CoherentFinite.generatingSectionsOfOver W M G
  let restricted := Stacks.AlgebraicGeometry.CoherentFinite.generatingSectionsRestrictLE M hUW
    sections
  have : Finite restricted.I := by
    simpa only [restricted, sections,
      Stacks.AlgebraicGeometry.CoherentFinite.generatingSectionsRestrictLE_I,
      Stacks.AlgebraicGeometry.CoherentFinite.generatingSectionsOfOver_I] using
      (SheafOfModules.GeneratingSections.IsFiniteType.finite (σ := G))
  exact Stacks.AlgebraicGeometry.CoherentFinite.finite_sections_of_generatingSections M hU
    restricted

/-- The affine-section finiteness statement for an actual native submodule. -/
theorem fg_sections_submodule_of_isFiniteType
    {X : Scheme.{u}} {M : X.Modules} (N : M.Submodule)
    [(show X.Modules from N.toSheafOfModules).IsQuasicoherent]
    [N.toSheafOfModules.IsFiniteType]
    (U : X.Opens) (hU : IsAffineOpen U) : (N.toSubmodule.obj (op U)).FG := by
  let R : RingCat.{u} := X.ringCatSheaf.obj.obj (op U)
  let P : Submodule R (M.val.obj (op U)) := N.toSubmodule.obj (op U)
  have hfinite : Module.Finite R P :=
    Stacks.AlgebraicGeometry.CoherentFinite.finite_sections
      (show X.Modules from N.toSheafOfModules) hU
  exact (Module.Finite.iff_fg (R := R) (N := P)).mp hfinite

end AlgebraicGeometry.Scheme.Modules
