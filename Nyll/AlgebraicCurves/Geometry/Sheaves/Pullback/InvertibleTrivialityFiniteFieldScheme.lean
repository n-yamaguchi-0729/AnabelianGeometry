/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Artinian
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.IsoUnitPullbackRigSectionIsoUnit
public import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebra

/-! # Triviality of invertible modules on schemes finite over a field -/

@[expose] public section

universe u

open CategoryTheory
open SchemeTheory.Affine.FiniteScheme
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_nonempty_iso_unit_of_forall_pullback_rigSection_iso_unit.S1C.NodeTriv

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

/-- An invertible module on a scheme finite over a field is trivial. -/
theorem nonempty_iso_unit_of_finite_over_field {K : Type u} [Field K]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of K)) [IsFinite f] {L : Y.Modules}
    (hL : IsInvertible L) : Nonempty (L ≅ SheafOfModules.unit Y.ringCatSheaf) := by
  let B := coordinateAlgebra f
  have : IsArtinianRing B := IsArtinianRing.of_finite K B
  have : DiscreteTopology Y := (coordinateIso f).inv.homeomorph.discreteTopology
  let V : Y → Y.Opens := fun x => ⟨{x}, isOpen_discrete _⟩
  have hcov : ⨆ x, V x = ⊤ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, rfl⟩⟩
  have hdisj : Pairwise fun x y => Disjoint (V x) (V y) := by
    intro x y hxy
    apply disjoint_iff.mpr
    ext z
    change (z = x ∧ z = y) ↔ False
    exact ⟨fun hz => hxy (hz.1.symm.trans hz.2), False.elim⟩
  refine nonempty_iso_unit_of_iSup_eq_top_of_pairwise_disjoint L V hcov hdisj ?_
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hL.exists_trivialization x
  have hVU : V x ≤ U := Set.singleton_subset_iff.mpr hx
  let j := Y.homOfLE hVU
  exact ⟨(Scheme.Modules.pullbackCongr (Y.homOfLE_ι hVU).symm).app L ≪≫
    ((Scheme.Modules.pullbackComp j U.ι).app L).symm ≪≫
    (Scheme.Modules.pullback j).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso j⟩

end AlgebraicGeometry.Scheme.Modules.IsInvertible
