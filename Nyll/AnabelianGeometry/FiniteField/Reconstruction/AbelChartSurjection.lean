/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.CurveFiniteDimensionalAdjoinSimple
public import Nyll.AlgebraicCurves.Places.Evaluation.IsRationalEvalAtEqAlgHom
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPlaceCharacters

/-! # Realization of affine curve characters on a common chart -/

public section

namespace AlgebraicCurve.Constructible

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {S : Finset F}

theorem chart_ne_pole {R : Place K F} (hr : R.uniformizer⁻¹ ∈ S) (P : chart K S) :
    P.val ≠ R := by
  intro he
  have h := P.val.ord_nonneg_of_mem (P.property _ hr)
  rw [he, R.ord_inv, R.ord_uniformizer] at h
  omega

variable [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]

/-- Including one function with a pole suffices for the character realization theorem. -/
theorem character_surjective {R : Place K F} (hr : R.uniformizer⁻¹ ∈ S) :
    Function.Surjective (character K S) := by
  intro χ
  let t := R.uniformizer⁻¹
  have ht : R.ord t = -1 := by
    unfold t
    rw [R.ord_inv, R.ord_uniformizer]
  have : FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F :=
    IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType
      (R.transcendental_of_ord_ne_zero (by rw [ht]; omega))
  let z : Algebra.adjoin K (S : Set F) := ⟨t, Algebra.subset_adjoin hr⟩
  have hn : z.val ≠ algebraMap K F (χ z) := by
    intro he
    change t = _ at he
    rw [he, R.ord_algebraMap] at ht
    omega
  obtain ⟨P, hP⟩ := exists_place_realizing_character t _ χ z hn
  have hm : P ∈ chart K S := fun f hf => (hP ⟨f, Algebra.subset_adjoin hf⟩).1
  exact ⟨⟨P, hm⟩, AlgHom.ext fun f => (hP f).2⟩

end AlgebraicCurve.Constructible
