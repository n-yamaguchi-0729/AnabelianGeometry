/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.SchemeTheory.Modules.ExteriorPower.ExteriorPowerLocal

/-! # Free models of exterior powers

Keep the original trivializing open when computing any exterior power.
For the top power the resulting unit model gives a rank-one free model.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} {n : ℕ} {U : X.Opens}

/-- Computing an exterior power on a chosen free chart. -/
theorem HasFreeModel.exteriorPowerIso (h : HasFreeModel n M U) (k : ℕ) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj (det k M) ≅
      det k (SheafOfModules.free.{u} (ULift.{u} (Fin n)) : U.toScheme.Modules)) := by
  exact h.map fun basis =>
    pullbackExteriorPowerIso k U M ≪≫ (sheafifiedExteriorPower U.toScheme k).mapIso basis

theorem HasFreeModel.det_rank_one (h : HasFreeModel n M U) :
    HasFreeModel 1 (det n M) U := by
  obtain ⟨e⟩ := h.exteriorPowerIso n
  apply (hasFreeModel_one_iff _ _).mpr
  exact (nonempty_exteriorPower_free_iso_unit U.toScheme n).map fun volume => e ≪≫ volume

theorem IsLocallyFreeOfRank.det_rank_one (h : IsLocallyFreeOfRank n M) :
    IsLocallyFreeOfRank 1 (det n M) :=
  ⟨fun x => (h.exists_trivialization x).imp fun _ localModel =>
    ⟨localModel.1, localModel.2.det_rank_one⟩⟩

theorem isInvertible_det_of_isLocallyFreeOfRank {X : Scheme.{u}} {n : ℕ} {M : X.Modules}
    (hM : Scheme.Modules.IsLocallyFreeOfRank n M) :
    Scheme.Modules.IsInvertible (Scheme.Modules.det n M) :=
  (isLocallyFreeOfRank_one_iff_isInvertible _).mp hM.det_rank_one

end AlgebraicGeometry.Scheme.Modules
