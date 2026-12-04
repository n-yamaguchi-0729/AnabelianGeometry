/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FunctionField.ShiftedSectionMinimality
public import Nyll.AlgebraicCurves.Places.ValuationRings.SemilocalUnits
public import Nyll.AlgebraicCurves.FunctionFields.Constants.SemilocalUnits

/-!
# Minimal pencils from actual semilocal units

A valuation-preserving isomorphism of the original groups of units at a finite
boundary preserves minimality. The proof constructs the needed preimage of a
target section by adding a constant that avoids its finitely many boundary
values. It therefore uses neither a map on the whole function field nor any
additivity of the unit-group isomorphism.
-/

@[expose] public section

open AlgebraicCurve Module

namespace AnabelianGeometry.FunctionField

variable {K F K₂ F₂ : Type*} [Field K] [Field F] [Algebra K F]
  [Field K₂] [Field F₂] [Algebra K₂ F₂]
  [IsCurveOver K F] [IsCurveOver K₂ F₂] [IsAlgClosed K₂]

/-- Minimality is preserved by a comparison of semilocal units and the original
place orders. Constant preservation and the shifted-section lift are derived
inside the proof from these data. -/
theorem isMinimal_semilocalUnits_map
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    [FiniteDimensional K₂ (LSpace (0 : Divisor K₂ F₂))]
    (hC : ConstantsAreBase K F) (hC₂ : ConstantsAreBase K₂ F₂)
    (S : Finset (Place K F)) (S₂ : Finset (Place K₂ F₂)) (hS₂ : S₂.Nonempty)
    (e : semilocalUnits (S : Set (Place K F)) ≃*
      semilocalUnits (S₂ : Set (Place K₂ F₂)))
    (v : Place K F ≃ Place K₂ F₂)
    (hord : ∀ P u, (v P).ord ((e u).val : F₂) = P.ord (u.val : F))
    {x : semilocalUnits (S : Set (Place K F))}
    (hx : IsMinimal (K := K) (x.val : F)) :
    IsMinimal (K := K₂) ((e x).val : F₂) := by
  have hconst := semilocalUnits_mem_constants_iff hC hC₂
    (S : Set (Place K F)) (S₂ : Set (Place K₂ F₂)) e v hord
  refine isMinimal_map_of_shifted_sections hC hC₂
    (fun u : semilocalUnits (S : Set (Place K F)) => (u.val : F))
    (fun u => ((e u).val : F₂)) v hord hconst (x := x) ?_ hx
  intro E₂ hE₂ hE₂pole y₂ hy₂
  have hreg (Q : Place K₂ F₂) (hQ : Q ∈ S₂) : 0 ≤ Q.ord y₂ := by
    have hxord : Q.ord ((e x).val : F₂) = 0 := (e x).property Q hQ
    have hEzero : E₂ Q = 0 := by
      have hnonneg := hE₂ Q
      change 0 ≤ E₂ Q at hnonneg
      have hnonpos := hE₂pole Q
      rw [hxord, neg_zero, max_self] at hnonpos
      exact le_antisymm hnonpos hnonneg
    rcases mem_lSpace_iff_ord.mp hy₂ with hyzero | hybound
    · rw [hyzero, Q.ord_zero]
    · simpa only [hEzero, neg_zero] using hybound Q
  obtain ⟨b, u₂, hu₂⟩ :=
    exists_add_constant_semilocalUnit_of_isAlgClosed S₂ hS₂ hreg
  refine ⟨b, e.symm u₂, ?_⟩
  rw [e.apply_symm_apply]
  exact hu₂

end AnabelianGeometry.FunctionField
