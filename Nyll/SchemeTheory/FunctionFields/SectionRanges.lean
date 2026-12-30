/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
import StacksFrontier.AlgebraicGeometry.FunctionField.SectionsIntersectionStalks

/-! # Subrings of the function field given by sections on open sets -/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- Sections over a nonempty open have image the infimum of the local rings over that open. -/
theorem Scheme.Opens.range_algebraMap_functionField_eq_iInf
    {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U] :
    (algebraMap Γ(X, U) X.functionField).range =
      ⨅ (x : X) (_ : x ∈ U), (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  ext z
  change z ∈ Set.range (X.germToFunctionField U) ↔ _
  rw [range_germToFunctionField_eq_iInter X U]
  constructor
  · intro hz
    exact Subring.mem_iInf.mpr fun x =>
      Subring.mem_iInf.mpr fun hx => Set.mem_iInter.mp hz ⟨x, hx⟩
  · intro hz
    exact Set.mem_iInter.mpr fun x =>
      (Subring.mem_iInf.mp ((Subring.mem_iInf.mp hz) (x : X))) x.property

/-- Local sections with a common function-field germ give a unique section on their union. -/
theorem Scheme.existsUnique_germToFunctionField_eq_of_iSup_eq
    {X : Scheme.{u}} [IsIntegral X] {ι : Type u} (V : ι → X.Opens) (W : X.Opens) (hV : iSup V = W)
    [hW : Nonempty W] [hVi : ∀ i, Nonempty (V i)]
    (f : X.functionField) (s : ∀ i, Γ(X, V i)) (hs : ∀ i, X.germToFunctionField (V i) (s i) = f) :
    ∃! t : Γ(X, W), X.germToFunctionField W t = f ∧
      ∀ i, X.presheaf.map (homOfLE (hV ▸ le_iSup V i : V i ≤ W)).op t = s i := by
  obtain ⟨t, ht⟩ := exists_germToFunctionField_eq_of_forall_mem_range X W f fun x => by
    have hx : x.val ∈ iSup V := by
      rw [hV]
      exact x.property
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨X.presheaf.germ (V i) x.val hi (s i),
      (X.algebraMap_germ_eq_germToFunctionField hi (s i)).trans (hs i)⟩
  refine ⟨t, ⟨ht, ?_⟩, ?_⟩
  · intro i
    let j : V i ⟶ W := homOfLE (hV ▸ le_iSup V i)
    obtain ⟨x⟩ := hVi i
    have hη : genericPoint X ∈ V i :=
      ((genericPoint_spec X).mem_open_set_iff (V i).isOpen).mpr
        ⟨x.val, Set.mem_univ _, x.property⟩
    have hres : X.germToFunctionField (V i) (X.presheaf.map j.op t) =
        X.germToFunctionField W t :=
      X.presheaf.germ_res_apply j (genericPoint X) hη t
    exact X.germToFunctionField_injective (V i) (hres.trans (ht.trans (hs i).symm))
  · intro t' ht'
    exact X.germToFunctionField_injective W (ht'.1.trans ht.symm)

end AlgebraicGeometry
