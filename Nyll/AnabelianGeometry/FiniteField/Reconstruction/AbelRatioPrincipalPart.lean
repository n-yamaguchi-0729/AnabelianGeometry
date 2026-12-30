/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFieldSections
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPrincipalPartValues

/-! # The principal part of a scalar divided by a normalized parameter -/

public section

open AlgebraicGeometry CategoryTheory NeronModelInfra
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicCurve.CurveModel

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)
  (V : M.C.TwoAffineOpenCover)

local notation "A" => V.cover M.toBase

variable [Nonempty V.U1] [Nonempty (V.U0 ⊓ V.U1 : M.C.Opens)]

/-- The quotient by a normalized parameter is regular on the overlap.
Its principal part on the second chart has exactly the prescribed coefficient. -/
theorem exists_overlap_quotient (P : Place K F) (hp : (M.placeEquiv.symm P).val ∉ V.U0)
    (t : (A).A1) (ht : M.chartRead V.U1 t ≠ 0)
    (hu : P.HasValue (P.uniformizer / M.chartRead V.U1 t) 1)
    (hr : ∀ R, (M.placeEquiv.symm R).val ∈ V.U1 → R ≠ P → R.ord (M.chartRead V.U1 t) = 0)
    (w : K) :
    ∃ z : (A).A01, z * (A).ρ1 t = algebraMap K (A).A01 w ∧
      ∀ R, (M.placeEquiv.symm R).val ∈ V.U1 →
        M.chartRead (V.U0 ⊓ V.U1) z -
          algebraMap K F (Finsupp.single P w R) / R.uniformizer ∈ R.toValuationSubring := by
  let f := M.chartRead V.U1 t
  have reg (R : Place K F) (h : (M.placeEquiv.symm R).val ∈ V.U1) (ne : R ≠ P) :
      algebraMap K F w / f ∈ R.toValuationSubring := by
    rw [div_eq_mul_inv]
    apply mul_mem (R.algebraMap_mem' w)
    rw [R.integral_iff_order, R.ord_inv, show R.ord f = 0 from hr R h ne, neg_zero]
  obtain ⟨z, hz⟩ := M.exists_chartRead (V.U0 ⊓ V.U1) (algebraMap K F w / f) fun R h =>
    reg R h.2 (by intro e; subst R; exact hp h.1)
  refine ⟨z, M.chartRead_injective (V.U0 ⊓ V.U1) ?_, fun R h => ?_⟩
  · have hres : M.chartRead (V.U0 ⊓ V.U1) ((A).ρ1 t) = f :=
      M.chartRead_restrict inf_le_right t
    have hmap : M.chartRead (V.U0 ⊓ V.U1) (algebraMap K (A).A01 w) = algebraMap K F w :=
      M.chartRead_algebraMap _ w
    erw [map_mul, hz, hres, hmap, div_mul_cancel₀ _ ht]
  · rw [hz]
    rcases eq_or_ne R P with rfl | ne
    · rw [Finsupp.single_eq_same, ← R.hasValue_uniformizer_mul_iff]
      have he := hu.mul (R.hasValue_algebraMap w)
      rw [one_mul, div_mul_eq_mul_div] at he
      rw [← mul_div_assoc]
      exact he
    · rw [Finsupp.single_eq_of_ne ne, map_zero, zero_div, sub_zero]
      exact reg R h ne

end AlgebraicCurve.CurveModel
