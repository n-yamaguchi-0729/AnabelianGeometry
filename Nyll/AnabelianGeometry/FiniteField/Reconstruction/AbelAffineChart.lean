/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Dimension.Free
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelChartSeparation

/-! # Affine coordinates for a cofinite set of places -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Divisor

variable (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K]

/-- A finite set of rational functions whose common domain of regularity
parametrizes the characters of its coordinate algebra bijectively. -/
structure IsChart (S : Finset F) : Prop where
  /-- The rational functions generate the full function field. -/
  generates : IntermediateField.adjoin K (S : Set F) = ⊤
  /-- Evaluation gives precisely one place per character. -/
  bijective : Function.Bijective (character K S)

variable {K} {S : Finset F}

theorem IsChart.fraction (h : IsChart K S) (f : F) :
    ∃ a b : Algebra.adjoin K (S : Set F), b.val ≠ 0 ∧ f = a.val / b.val := by
  by_cases hf : f = 0
  · exact ⟨0, 1, one_ne_zero, by change f = (0 : F) / 1; rw [hf, zero_div]⟩
  have hm : f ∈ IntermediateField.adjoin K (S : Set F) := by
    rw [h.generates]
    exact IntermediateField.mem_top
  obtain ⟨x, hx, y, hy, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hm
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_, he⟩
  intro h
  change y = 0 at h
  rw [h, div_zero] at he
  exact hf he

variable [Algebra.EssFiniteType K F]

/-- Any prescribed finite set of rational functions can be included. -/
theorem exists_chart (R : Place K F) (T : Finset F) :
    ∃ S : Finset F, T ⊆ S ∧ IsChart K S := by
  classical
  let D : Divisor K F := Finsupp.single R (2 * (genusFF K F : ℤ) + 1)
  have hd : D.degree = 2 * (genusFF K F : ℤ) + 1 := by
    unfold D
    rw [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  obtain ⟨W, hw⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  have he := ell_of_canonical_formula hw D (by omega)
  have : Module.Finite K (LSpace D) :=
    Module.finite_of_finrank_pos (show 0 < ell D by omega)
  let b := Module.finBasis K (LSpace D)
  obtain ⟨U, hu⟩ := IntermediateField.fg_top_iff.mpr
    (inferInstance : Algebra.EssFiniteType K F)
  let V := Finset.univ.image (fun i => (b i).val)
  let S := insert R.uniformizer⁻¹ (T ∪ U ∪ V)
  have hT : T ⊆ S := fun _ h => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hU : (U : Set F) ⊆ S := fun _ h => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hb : ∀ i, (b i).val ∈ S := fun i => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hr : R.uniformizer⁻¹ ∈ S := Finset.mem_insert_self _ _
  refine ⟨S, hT, ?_, ?_⟩
  · exact top_le_iff.mp (hu.symm.trans_le (IntermediateField.adjoin.mono K _ _ hU))
  · exact ⟨character_injective hr hd.ge (fun _ h => Finsupp.single_eq_of_ne h) b hb,
      character_surjective hr⟩

end AlgebraicCurve.Constructible
