/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MulMemLSpaceAdd
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelRationalOrders

/-! # Representing sections of a moving divisor by fractions in a fixed space -/

public section

universe u

namespace AlgebraicCurve.Constructible

open Divisor

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}

/-- A quotient is a rational family even at parameters at which the denominator
is the zero function. -/
theorem LinearFamily.div {a b : I → F} (ha : LinearFamily x a) (hb : LinearFamily x b) :
    RationalFamily x (fun i => a i / b i) := by
  classical
  let c := fun i => if b i = 0 then (1 : K) else 0
  have hc : Scalar x c :=
    Scalar.branch hb.zero (Scalar.const x 1) (Scalar.const x 0)
      (fun _ hi => ite_eq_left hi) (fun _ hi => ite_eq_right hi)
  have hd := hb.add ((LinearFamily.const (1 : F)).smul hc)
  refine ⟨_, _, ha.smul ((Scalar.const x 1).sub hc), hd, ?_⟩
  intro i
  change b i + c i • (1 : F) ≠ 0 ∧
    a i / b i * (b i + c i • (1 : F)) = (1 - c i) • a i
  unfold c
  by_cases hi : b i = 0
  · rw [ite_eq_left hi, hi, div_zero, one_smul, zero_add, sub_self, zero_smul, zero_mul]
    exact ⟨one_ne_zero, rfl⟩
  · rw [ite_eq_right hi, zero_smul, add_zero, sub_zero, one_smul, div_mul_cancel₀ _ hi]
    exact ⟨hi, rfl⟩

variable [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]

theorem section_as_fraction (R : Place K F) {D M U : Divisor K F} (hu : |D| ≤ U)
    (hd : 2 * (genusFF K F : ℤ) ≤ M.degree - U.degree) {f : F} (hf : f ∈ LSpace D) :
    ∃ a b : LSpace M, f = a.val / b.val := by
  have hd' : 2 * (genusFF K F : ℤ) ≤ (M - U).degree := by rw [map_sub]; exact hd
  obtain ⟨b, hb⟩ := exists_unit_section hd' R
  have hn := (effective_coeff_of_eval_ne_zero (hb.trans_ne one_ne_zero)).1
  have hm : b.val ∈ LSpace M :=
    lSpace_mono (sub_le_self _ ((abs_nonneg D).trans hu)) b.property
  have ha := mul_mem_lSpace_add (lSpace_mono ((le_abs_self D).trans hu) hf) b.property
  rw [show U + (M - U) = M by abel] at ha
  exact ⟨⟨f * b.val, ha⟩, ⟨b.val, hm⟩, (eq_div_iff hn).mpr rfl⟩

theorem DivisorFamily.exists_fraction (R : Place K F) {D : I → Divisor K F}
    (h : DivisorFamily x D) :
    ∃ M : Divisor K F, ∀ i, ∀ f ∈ LSpace (D i), ∃ a b : LSpace M, f = a.val / b.val := by
  obtain ⟨m, hm⟩ := h.bound
  let M : Divisor K F := Finsupp.single R (2 * (genusFF K F : ℤ) + m)
  have hd : M.degree = 2 * (genusFF K F : ℤ) + m := by
    unfold M
    rw [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  refine ⟨M, ?_⟩
  intro i f hf
  obtain ⟨U, hu, hu'⟩ := hm i
  exact section_as_fraction R hu (by omega) hf

end AlgebraicCurve.Constructible
