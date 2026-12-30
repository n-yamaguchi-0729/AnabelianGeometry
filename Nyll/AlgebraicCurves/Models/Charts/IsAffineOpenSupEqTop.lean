/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen

/-! # An affine pair covering a proper smooth curve -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicCurve.exists_isAffineOpen_sup_eq_top
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (haff : ∀ F : Finset C, ∃ U : C.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U) :
    ∃ U V : C.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) ∧ U ⊔ V = ⊤ := by
  classical
  obtain ⟨U, affine, generic, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := C) (x := genericPoint C) (U := ⊤) trivial
  have outside := AlgebraicCurve.finite_compl_of_isOpen c U ⟨_, generic⟩
  obtain ⟨V, affineV, contains⟩ := haff outside.toFinset
  have cover : U ⊔ V = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact or_iff_not_imp_left.mpr fun h => contains x (outside.mem_toFinset.mpr h)
  have : C.IsSeparated := by
    constructor
    rw [terminal.hom_ext (terminal.from C) (c ≫ terminal.from _)]
    infer_instance
  exact ⟨U, V, affine, affineV, affine.inf affineV, cover⟩
