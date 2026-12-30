/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.Filter.Finite
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCanonicalPencil
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGeneralLine
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelReducedPencil

/-! # Density of reduced canonical divisors in every characteristic -/

public section

universe u

open Filter

namespace AlgebraicCurve.Divisor

open Constructible LSpace

variable {K F I : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W : Divisor K F} [Finite I]

/-- A general canonical form avoids any prescribed finite set of points. -/
theorem eventually_canonical_avoids (hw : IsCanonicalClass W)
    (hg : 0 < genusFF K F) (b : Module.Basis I K (LSpace W)) (S : Finset (Place K F)) :
    ∀ᶠ x in general K I, ∀ P ∈ S, evalAtPoint W P (b.equivFun.symm x) ≠ 0 := by
  apply S.finite_toSet.eventually_all.mpr
  intro P _
  obtain ⟨a, ha⟩ := hw.exists_evalAtPoint_one hg P
  exact eventually_general_linear_ne_zero b (evalAtPoint W P) (a := a)
    (by rw [ha]; exact one_ne_zero)

/-- Choose a section with a simple zero, then vary it along a line in the
full coefficient space. Every given basic open contains a reduced section. -/
theorem frequently_reduced_canonical (p : Place K F) (hw : IsCanonicalClass W)
    (hg : 2 ≤ genusFF K F) (b : Module.Basis I K (LSpace W)) :
    ∃ᶠ x in general K I, (b.equivFun.symm x).val ≠ 0 ∧
      ∀ Q, (divOf (b.equivFun.symm x).val + W : Divisor K F) Q ≤ 1 := by
  obtain ⟨β, P, hb, hp⟩ := exists_section_simple_zero p (W := W) (by rw [hw.2]; exact hg)
  intro hneg
  have hline := eventually_general_on_line hneg (b.equivFun β)
  have havoid := eventually_canonical_avoids hw (by omega) b (divOf β.val + W).support
  obtain ⟨x, hx, ha⟩ := (hline.and havoid).exists
  obtain ⟨t, ht, ht'⟩ := (hx.and (eventually_reduced_pencil hb hp ha)).exists
  apply ht
  rw [map_add, map_smul, LinearEquiv.symm_apply_apply]
  exact ht'

end AlgebraicCurve.Divisor
