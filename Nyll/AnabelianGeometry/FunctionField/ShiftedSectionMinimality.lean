/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.MinimalPencils
public import Mathlib.Data.Finsupp.Order

/-! # Transport of a minimal pencil through sections shifted by constants -/

public section

open AlgebraicCurve Module

namespace AnabelianGeometry.FunctionField

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]

/-- Minimality transports through a comparison of function values whenever
smaller target sections can be lifted after adding a constant. A comparison of
all elements of the two fields is not required. This is the common proof used
by whole-field comparisons and by actual semilocal-unit comparisons. -/
theorem isMinimal_map_of_shifted_sections
    {K₂ F₂ T : Type*} [Field K₂] [Field F₂] [Algebra K₂ F₂]
    [IsCurveOver K₂ F₂] [IsAlgClosed K₂]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    [FiniteDimensional K₂ (LSpace (0 : Divisor K₂ F₂))]
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (f : T → F) (g : T → F₂) (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P t, (v P).ord (g t) = P.ord (f t))
    (hconst : ∀ t, g t ∈ Set.range (algebraMap K₂ F₂) ↔
      f t ∈ Set.range (algebraMap K F))
    {x : T}
    (hshift : ∀ (E₂ : Divisor K₂ F₂), 0 ≤ E₂ →
      (∀ Q, E₂ Q ≤ max 0 (-Q.ord (g x))) →
      ∀ y₂ ∈ LSpace E₂, ∃ (b : K₂) (t : T), g t = y₂ + algebraMap K₂ F₂ b)
    (hx : IsMinimal (K := K) (f x)) : IsMinimal (K := K₂) (g x) := by
  classical
  have hxc := hx.not_constant hC
  obtain ⟨D, hD, hell⟩ := hx
  let D₂ : Divisor K₂ F₂ := D.mapDomain v
  have hD₂ : ∀ Q, D₂ Q = max 0 (-Q.ord (g x)) := by
    intro Q
    obtain ⟨P, rfl⟩ := v.surjective Q
    rw [show D₂ (v P) = D P from Finsupp.mapDomain_apply_of_injective v.injective D P,
      hD, hord]
  apply isMinimal_of_smaller_sections_constant hC₂ hD₂
    (fun h => hxc ((hconst x).mp h))
  intro E₂ hE₂ hED₂ y₂ hy₂
  let E : Divisor K F := E₂.mapDomain v.symm
  have hEapply (P : Place K F) : E P = E₂ (v P) := by
    exact Finsupp.mapDomain_equiv_apply (f := v.symm) E₂ P
  have hE : 0 ≤ E := fun P => by rw [hEapply]; exact hE₂ (v P)
  have hED : E < D := by
    apply lt_of_le_of_ne
    · intro P
      rw [hEapply]
      have h := hED₂.le (v P)
      rw [show D₂ (v P) = D P from
        Finsupp.mapDomain_apply_of_injective v.injective D P] at h
      exact h
    · intro heq
      apply ne_of_lt hED₂
      ext Q
      obtain ⟨P, rfl⟩ := v.surjective Q
      rw [show D₂ (v P) = D P from
        Finsupp.mapDomain_apply_of_injective v.injective D P]
      exact (hEapply P).symm.trans (congrArg (fun A : Divisor K F => A P) heq)
  have hbound (Q : Place K₂ F₂) : E₂ Q ≤ max 0 (-Q.ord (g x)) := by
    rw [← hD₂ Q]
    exact hED₂.le Q
  obtain ⟨b, t, ht⟩ := hshift E₂ hE₂ hbound y₂ hy₂
  have hyShift : y₂ + algebraMap K₂ F₂ b ∈ LSpace E₂ :=
    (LSpace E₂).add_mem hy₂ (lSpace_mono hE₂ (algebraMap_mem_lSpace_zero b))
  have hy : f t ∈ LSpace E := by
    apply mem_lSpace_iff_ord.mpr
    right
    intro P
    rw [hEapply, ← hord P t, ht]
    rcases mem_lSpace_iff_ord.mp hyShift with hz | h
    · rw [hz, (v P).ord_zero]
      have hnonneg := hE₂ (v P)
      change 0 ≤ E₂ (v P) at hnonneg
      omega
    · exact h (v P)
  have hc := minimal_pole_has_only_constant_smaller_sections hC hD hell hE hED _ hy
  obtain ⟨a, ha⟩ := (hconst t).mpr hc
  refine ⟨a - b, ?_⟩
  rw [map_sub, ha, ht, add_sub_cancel_right]

end AnabelianGeometry.FunctionField
