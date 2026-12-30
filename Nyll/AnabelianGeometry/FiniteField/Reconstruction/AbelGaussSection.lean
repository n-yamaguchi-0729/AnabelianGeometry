/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaGauss
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionEvaluation
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The Gauss line in a fixed canonical system -/

@[expose] public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {D W : Divisor K F}

/-- The Gauss line consists of products of sections in a theta class
and its canonical complement. We work with nonzero representatives. -/
def IsGaussSection (D : Divisor K F) {W : Divisor K F} (α : LSpace W) : Prop :=
  α.val ≠ 0 ∧ ∃ x ∈ LSpace D, ∃ y ∈ LSpace (W - D), α.val = x * y

/-- The two factors can be interchanged. -/
theorem IsGaussSection.canonical_sub {α : LSpace W} (h : IsGaussSection D α) :
    IsGaussSection (W - D) α := by
  obtain ⟨hn, x, hx, y, hy, he⟩ := h
  refine ⟨hn, y, hy, x, ?_, he.trans (mul_comm x y)⟩
  rw [sub_sub_cancel]
  exact hx

/-- In a one-dimensional complete system every function is a constant
multiple of any given nonzero section. -/
theorem exists_smul_of_ell_one (hd : ell D = 1) {x y : F} (hx : x ∈ LSpace D)
    (hne : x ≠ 0) (hy : y ∈ LSpace D) : ∃ c : K, c • x = y := by
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hd hx hne] at hy
  exact Submodule.mem_span_singleton.mp hy

variable [IsCurveOver K F]

private theorem zero_divisor_mem {x : F} (hx : x ∈ LSpace D) (hne : x ≠ 0) :
    divOf x + D ∈ completeLinearSystem D := by
  constructor
  · intro v
    have h := (mem_lSpace_iff_ord.mp hx).resolve_left hne v
    rw [zero_apply, add_apply, divOf_coeff]
    omega
  · rw [add_sub_cancel_right]
    exact mem_principal.mp (divOf_mem_principal hne)

/-- The zero divisor of a Gauss representative contains the effective
theta representative. This links the section and incidence descriptions. -/
theorem IsGaussSection.incidence [IsAlgClosed K] [Algebra.EssFiniteType K F]
    (p : Place K F) (hw : IsCanonicalClass W) (hd : IsThetaStar D)
    {α : LSpace W} (h : IsGaussSection D α) :
    ∃ E ∈ completeLinearSystem D, GaussIncidence E (divOf α.val + W) := by
  obtain ⟨hn, x, hx, y, hy, he⟩ := h
  have hn' : x * y ≠ 0 := he ▸ hn
  have he' := zero_divisor_mem hx (left_ne_zero_of_mul hn')
  have ht := zero_divisor_mem hy (right_ne_zero_of_mul hn')
  have hc := zero_divisor_mem α.property hn
  refine ⟨divOf x + D, he', (isThetaStar_iff_of_principal he'.2).mpr hd,
    he'.1, ((mem_canonicalSystem_iff p hw _).mp hc).2, ?_⟩
  rw [he, divOf_mul (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')]
  apply sub_nonneg.mp
  rw [show divOf x + divOf y + W - (divOf x + D) = divOf y + (W - D) by abel]
  exact ht.1

/-- The product is independent of both representatives up to a single
nonzero scalar. -/
theorem IsGaussSection.proportional [IsAlgClosed K] [Algebra.EssFiniteType K F]
    (p : Place K F) (hw : IsCanonicalClass W) (hd : IsThetaStar D)
    {α β : LSpace W} (hα : IsGaussSection D α) (hβ : IsGaussSection D β) :
    ∃ c : K, c ≠ 0 ∧ c • α = β := by
  obtain ⟨hn, x, hx, y, hy, he⟩ := hα
  obtain ⟨hn', x', hx', y', hy', he'⟩ := hβ
  have hnxy : x * y ≠ 0 := he ▸ hn
  obtain ⟨c, hc⟩ := exists_smul_of_ell_one hd.2 hx (left_ne_zero_of_mul hnxy) hx'
  obtain ⟨d, hd'⟩ := exists_smul_of_ell_one (hd.canonical_sub p hw).2 hy
    (right_ne_zero_of_mul hnxy) hy'
  have heq : (c * d) • α = β := by
    apply Subtype.ext
    change (c * d) • α.val = β.val
    rw [he, he', ← hc, ← hd', Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      map_mul, mul_mul_mul_comm]
  refine ⟨c * d, ?_, heq⟩
  intro hz
  rw [hz, zero_smul] at heq
  exact hn' (congrArg Subtype.val heq.symm)

end AlgebraicCurve.Divisor
