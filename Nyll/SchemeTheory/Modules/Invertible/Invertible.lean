/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Rank one and invertible modules

The comparison is made on each individual open, so the same neighbourhoods
and pullback maps work for both notions. Base change follows from the
Stacks comparison for restrictions of free modules.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

instance Scheme.Hom.opensMapFinal {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (TopologicalSpace.Opens.map f.base).Final :=
  CategoryTheory.final_of_representablyFlat _

namespace Scheme.Modules

variable {X : Scheme.{u}}

/-- Triviality on a specified open, with the unit as target. -/
abbrev HasUnitModel (M : X.Modules) (U : X.Opens) : Prop :=
  Nonempty ((pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- Local triviality of a line bundle. -/
structure IsInvertible (M : X.Modules) : Prop where
  /-- The opens on which the unit gives a model cover the scheme. -/
  exists_trivialization : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ HasUnitModel M U

/-- Switching from a one-element basis to a unit trivialization preserves the open. -/
theorem hasFreeModel_one_iff (M : X.Modules) (U : X.Opens) :
    HasFreeModel 1 M U ↔ HasUnitModel M U := by
  let e : (SheafOfModules.free.{u} (ULift.{u} (Fin 1)) : U.toScheme.Modules) ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
    Limits.coproductUniqueIso (fun _ : ULift.{u} (Fin 1) =>
      (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules))
  exact ⟨Nonempty.map fun iso => iso ≪≫ e, Nonempty.map fun iso => iso ≪≫ e.symm⟩

theorem isLocallyFreeOfRank_one_iff_isInvertible (M : X.Modules) :
    IsLocallyFreeOfRank 1 M ↔ IsInvertible M := by
  have covers : (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ HasFreeModel 1 M U) ↔
      ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ HasUnitModel M U :=
    forall_congr' fun _ => exists_congr fun U => and_congr Iff.rfl (hasFreeModel_one_iff M U)
  exact ⟨fun h => ⟨covers.mp h.exists_trivialization⟩,
    fun h => ⟨covers.mpr h.exists_trivialization⟩⟩

theorem IsInvertible.unit (X : Scheme.{u}) :
    IsInvertible (SheafOfModules.unit X.ringCatSheaf) := by
  have model (U : X.Opens) : HasUnitModel (SheafOfModules.unit X.ringCatSheaf) U :=
    ⟨pullbackUnitIso U.ι⟩
  exact ⟨fun x => ⟨⊤, trivial, model ⊤⟩⟩

theorem IsInvertible.pullback {Y : Scheme.{u}} (f : X ⟶ Y) {L : Y.Modules} (hL : IsInvertible L) :
    IsInvertible ((Modules.pullback f).obj L) :=
  (isLocallyFreeOfRank_one_iff_isInvertible _).mp
    (IsLocallyFreeOfRank.pullback f ((isLocallyFreeOfRank_one_iff_isInvertible L).mpr hL))

end Scheme.Modules
end AlgebraicGeometry
