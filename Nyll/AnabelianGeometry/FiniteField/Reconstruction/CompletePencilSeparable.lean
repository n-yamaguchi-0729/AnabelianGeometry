/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTrdegEqOne
import Mathlib.RingTheory.Smooth.Field
import StacksFrontier.FieldTheory.FrobeniusDegree
import StacksFrontier.FieldTheory.PBasisRank
import StacksFrontier.FieldTheory.SeparableCompositumFrobenius

/-! # A nonconstant section of a complete pencil is separating -/

public section

universe u

open IntermediateField

namespace AlgebraicCurve.Divisor

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {D : Divisor K F}

/-- For an effective divisor, membership of a positive power bounds all lower powers. -/
theorem pow_mem_lSpace_of_pow_mem (hD : 0 ≤ D) {z : F} {n i : ℕ}
    (hn : z ^ n ≠ 0) (h : z ^ n ∈ LSpace D) (hi : i ≤ n) : z ^ i ∈ LSpace D := by
  refine mem_lSpace_iff_ord.mpr (Or.inr fun P => ?_)
  have hp (k : ℕ) : P.ord (z ^ k) = (k : ℤ) * P.ord z := by
    simpa only [zpow_natCast] using P.ord_zpow z (k : ℤ)
  rw [hp]
  rcases le_total 0 (P.ord z) with hz | hz
  · exact (neg_nonpos.mpr (show 0 ≤ D P from hD P)).trans
      (mul_nonneg (Int.natCast_nonneg i) hz)
  · have hP := (mem_lSpace_iff_ord.mp h).resolve_left hn P
    rw [hp] at hP
    exact hP.trans (mul_le_mul_of_nonpos_right (Int.ofNat_le.mpr hi) hz)

/-- If a transcendental section were a proper power, the section space
would contain the three independent powers with exponents zero, one and two. -/
theorem ne_pow_of_complete_pencil (hD : 0 ≤ D) (hℓ : ell D = 2)
    {x : F} (hx : x ∈ LSpace D) (ht : Transcendental K x)
    {n : ℕ} (hn : 2 ≤ n) (z : F) : z ^ n ≠ x := by
  rintro rfl
  have hz : Transcendental K z := fun h => ht (h.isIntegral.pow n).isAlgebraic
  let a : Fin 3 → LSpace D := fun i =>
    ⟨z ^ i.val, pow_mem_lSpace_of_pow_mem hD ht.ne_zero hx (by omega)⟩
  have hi : LinearIndependent K a := by
    apply LinearIndependent.of_comp (LSpace D).subtype
    exact (linearIndependent_pow_of_transcendental hz).comp (Fin.val : Fin 3 → ℕ) Fin.val_injective
  have : Module.Finite K (LSpace D) := Module.finite_of_finrank_pos (show 0 < ell D by omega)
  have h : 3 ≤ ell D := by simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  omega

/-- A nonconstant function in a two-dimensional complete linear system with
effective divisor gives a separating coordinate, even in the presence of a fixed part. -/
theorem isSeparable_of_complete_pencil [IsAlgClosed K] [IsCurveOver K F]
    [Algebra.EssFiniteType K F] (hD : 0 ≤ D) (hℓ : ell D = 2)
    {x : F} (hx : x ∈ LSpace D) (ht : Transcendental K x) : Algebra.IsSeparable K⟮x⟯ F := by
  have : FiniteDimensional K⟮x⟯ F :=
    IsCurveOver.finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType ht
  obtain ⟨p, hp⟩ := ExpChar.exists K
  have := hp
  cases hp with
  | zero =>
    have : CharZero K⟮x⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮x⟯).injective
    infer_instance
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
    have hdeg : Module.finrank (compositumFrobenius K F p) F = p := by
      rw [finrank_compositumFrobenius_eq_pow_trdeg, IsCurveOver.trdeg_eq_one,
        Cardinal.one_toNat, pow_one]
    let t : K⟮x⟯ := ⟨x, mem_adjoin_simple_self K x⟩
    have hm : algebraMap K⟮x⟯ F t ∉ compositumFrobenius K F p := by
      rw [compositumFrobenius_eq_fieldRange_frobenius K F p]
      rintro ⟨z, hz⟩
      exact ne_pow_of_complete_pencil hD hℓ hx ht hp.two_le z hz
    exact isSeparable_of_notMem_compositumFrobenius p hdeg
      (fun a => ⟨algebraMap K K⟮x⟯ a, (IsScalarTower.algebraMap_apply K K⟮x⟯ F a).symm⟩) hm

end AlgebraicCurve.Divisor
