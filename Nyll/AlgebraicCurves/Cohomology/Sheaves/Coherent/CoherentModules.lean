/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Flatness.PureModules.Purity

public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Finiteness.Defs
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial

/-! # Affine finiteness from local triviality -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.OModulePresheaf

open Scheme.Modules (toOModulePresheaf)
open TopologicalSpace

theorem isFiniteType_of_local_units {V : Scheme.{u}} (M : V.Modules)
    (htriv : ∀ x : V, ∃ U : V.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅
        SheafOfModules.unit U.toScheme.ringCatSheaf)) :
    M.IsFiniteType := by
  let := M.isQuasicoherent_of_locallyTrivial htriv
  have localUnits := htriv
  choose U mem trivializations using localUnits
  have cover : IsOpenCover U :=
    IsOpenCover.mk (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, mem x⟩)
  apply AlgebraicGeometry.Modules.isFiniteType_of_restrict M U cover
  intro x
  obtain ⟨e⟩ := trivializations x
  exact AlgebraicGeometry.Modules.isFiniteType_of_iso
    (e.symm ≪≫ (Scheme.Modules.restrictFunctorIsoPullback (U x).ι).symm.app M)
    (AlgebraicGeometry.structureSheaf_isFiniteType _)

theorem isCoherent_ofModules_of_locallyTrivial
    {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R)) (M : V.Modules)
    (htriv : ∀ x : V, ∃ U : V.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit
        U.toScheme.ringCatSheaf)) :
    (toOModulePresheaf π M).IsCoherent := by
  let := M.isQuasicoherent_of_locallyTrivial htriv
  have := isFiniteType_of_local_units M htriv
  exact Scheme.Modules.toOModulePresheaf_isCoherent π M

end AlgebraicGeometry.OModulePresheaf
