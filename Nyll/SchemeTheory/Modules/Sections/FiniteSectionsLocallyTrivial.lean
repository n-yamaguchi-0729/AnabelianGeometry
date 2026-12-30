/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic

public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteTypeAffineSections
public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentAffineLocalization
public import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
public import StacksFrontier.AlgebraicGeometry.Modules.CoherentLocal
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentLocal
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankBaseOpen
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType.Basis

/-!
# Affine sections of a locally trivial module

Local trivializations give quasi-coherence and finite type by the Zariski-local criteria.
The canonical finite-type comparison then gives finite modules of sections on affine opens.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

private theorem exists_trivializing_cover {X : Scheme.{u}} (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)) :
    ∃ V : X → X.Opens, IsOpenCover V ∧
      ∀ x, Nonempty (M.restrict (V x).ι ≅ SheafOfModules.unit (V x).toScheme.ringCatSheaf) := by
  choose V hx he using htriv
  refine ⟨V, IsOpenCover.mk ?_, fun x => ?_⟩
  · apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  · obtain ⟨e⟩ := he x
    exact ⟨(restrictFunctorIsoPullback (V x).ι).app M ≪≫ e⟩

/-- A module which is locally isomorphic to the unit module is quasi-coherent. -/
theorem isQuasicoherent_of_locallyTrivial {X : Scheme.{u}} (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)) :
    M.IsQuasicoherent := by
  obtain ⟨V, hV, he⟩ := exists_trivializing_cover M htriv
  refine Stacks.Modules.isQuasicoherent_of_restrict M V hV.iSup_eq_top fun x => ?_
  obtain ⟨e⟩ := he x
  exact (SheafOfModules.isQuasicoherent (V x).toScheme.ringCatSheaf).prop_of_iso
    e.symm (Stacks.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit
      (R := (V x).toScheme.ringCatSheaf))

/-- A module which is locally isomorphic to the unit module is finite locally free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_locallyTrivial {X : Scheme.{u}} (M : X.Modules)
    (htriv : ∀ x : X, ∃ (W : X.Opens), x ∈ W ∧
      Nonempty ((pullback W.ι).obj M ≅ SheafOfModules.unit W.toScheme.ringCatSheaf)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M 1 := by
  refine isFiniteLocallyFreeOfRank_of_forall_restrictIso M 1 fun x => ?_
  obtain ⟨W, hxW, ⟨e⟩⟩ := htriv x
  let eFree : _root_.SheafOfModules.free (R := W.toScheme.ringCatSheaf) PUnit.{u + 1} ≅
      _root_.SheafOfModules.unit W.toScheme.ringCatSheaf :=
    Limits.coproductUniqueIso (fun _ : PUnit.{u + 1} =>
      _root_.SheafOfModules.unit W.toScheme.ringCatSheaf)
  exact ⟨W, hxW, PUnit.{u + 1}, ⟨punitEquivFinOne⟩,
    ⟨(restrictFunctorIsoPullback W.ι).app M ≪≫ e ≪≫ eFree.symm⟩⟩

/-- Pass from local unit models to tensor invertibility via the rank-one criterion. -/
theorem IsInvertible.stacksLine {X : Scheme.{u}} {M : X.Modules} (h : IsInvertible M) :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
  Stacks.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one X M
    (M.isFiniteLocallyFreeOfRank_one_of_locallyTrivial h.exists_trivialization)

/-- A local trivialization gives the localization conditions for the restriction to an affine
basic open. -/
theorem isLocalization_basicOpen_of_locallyTrivial {X : Scheme.{u}} (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (U : X.affineOpens) (f : Γ(X, U.val)) : BasicOpenLocalization M U.val f := by
  have : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial htriv
  exact basicOpenLocalization_of_isQuasicoherent M U f

/-- A locally trivial module has finitely generated sections over every affine open. -/
theorem finite_sections_of_locallyTrivial {X : Scheme.{u}} (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (U : X.affineOpens) : Module.Finite Γ(X, U.val) Γ(M, U.val) := by
  obtain ⟨V, hV, he⟩ := exists_trivializing_cover M htriv
  have : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial htriv
  have : M.IsFiniteType := by
    refine AlgebraicGeometry.Modules.isFiniteType_of_restrict M V hV fun x => ?_
    obtain ⟨e⟩ := he x
    exact AlgebraicGeometry.Modules.isFiniteType_of_iso e.symm inferInstance
  exact Stacks.AlgebraicGeometry.CoherentFinite.finite_sections M U.property

end AlgebraicGeometry.Scheme.Modules
