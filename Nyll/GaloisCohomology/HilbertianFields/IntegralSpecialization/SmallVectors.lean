/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Height
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Small integral vectors near a linear subspace

A vector of size at most a constant times `v t ^ D` lies in a given
subspace over the fraction field when it is congruent to an integral
vector in that subspace modulo `t ^ (D + 1)`, for sufficiently large
`v t`. The threshold is uniform in both vectors.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields.IntegralSpecialization

variable {α R L : Type*} [CommRing R] [IsDomain R] [Field L] [Algebra R L] [IsFractionRing R L]

private theorem integral_equation (R : Type*) [CommRing R] [IsDomain R]
    [Algebra R L] [IsFractionRing R L] [Fintype α] (ℓ : (α → L) →ₗ[L] L) :
    ∃ z : α → R, ∀ y : α → R, ℓ (algebraMap R L ∘ y) = 0 ↔ ∑ i, z i * y i = 0 := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    fun i : α ↦ ℓ (Pi.single i 1)
  have hd' : ∀ i : α, ∃ a : R,
      algebraMap R L a = algebraMap R L d.val * ℓ (Pi.single i 1) := by
    intro i
    obtain ⟨a, ha⟩ := hd i
    exact ⟨a, by simpa only [Algebra.smul_def] using ha⟩
  choose z hz using hd'
  refine ⟨z, fun y ↦ ?_⟩
  have h : algebraMap R L d.val * ℓ (algebraMap R L ∘ y) =
      algebraMap R L (∑ i, z i * y i) := by
    rw [← LinearMap.sum_single_apply (fun _ : α ↦ L) (algebraMap R L ∘ y),
      map_sum, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h₁ : Pi.single i (algebraMap R L (y i)) =
        algebraMap R L (y i) • (Pi.single i 1 : α → L) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [Function.comp_apply, h₁, map_smul, smul_eq_mul, map_mul, hz i, mul_assoc,
      mul_comm (algebraMap R L (y i))]
  have hinj := IsFractionRing.injective R L
  have hd₀ : algebraMap R L d.val ≠ 0 := by
    rw [← map_zero (algebraMap R L), hinj.ne_iff]
    exact nonZeroDivisors.ne_zero d.prop
  rw [← map_eq_zero_iff (algebraMap R L) hinj (x := ∑ i, z i * y i), ← h,
    mul_eq_zero, or_iff_right hd₀]

private theorem equation_of_congruence [Fintype α] (v : AbsoluteValue R ℕ)
    (z : α → R) (C : α → ℕ) (D : ℕ) {t : R} (ht : t ≠ 0)
    (ht' : ∑ i, v (z i) * C i < v t) (x y : α → R) (hx : ∑ i, z i * x i = 0)
    (hy : ∀ i, v (y i) ≤ C i * v t ^ D) (h : ∀ i, t ^ (D + 1) ∣ x i - y i) :
    ∑ i, z i * y i = 0 := by
  have h₁ : t ^ (D + 1) ∣ ∑ i, z i * y i := by
    apply dvd_neg.mp
    rw [← zero_sub, ← hx, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h i) (z i)
  have h₂ : v (∑ i, z i * y i) < v (t ^ (D + 1)) := by
    rw [map_pow, pow_succ']
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right ht' (pow_pos (v.pos ht) D))
    rw [Finset.sum_mul]
    apply (height_sum_le v ..).trans
    apply Finset.sum_le_sum
    intro i _
    rw [map_mul, mul_assoc]
    exact Nat.mul_le_mul_left _ (hy i)
  exact v.eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (map_dvd v h₁) h₂)

/-- Congruence to an integral vector in a subspace over the fraction field
implies actual membership for sufficiently small vectors. The exponent and
constants are fixed before selecting the spacing or either vector. -/
theorem exists_subspace_threshold [Finite α] (v : AbsoluteValue R ℕ) (V : Submodule L (α → L))
    (C : α → ℕ) (D : ℕ) :
    ∃ T : ℕ, ∀ t : R, t ≠ 0 → T < v t → ∀ x y : α → R,
      (algebraMap R L ∘ x) ∈ V → (∀ i, v (y i) ≤ C i * v t ^ D) →
      (∀ i, t ^ (D + 1) ∣ x i - y i) → (algebraMap R L ∘ y) ∈ V := by
  let := Fintype.ofFinite α
  let e := (Module.finBasis L ((α → L) ⧸ V)).equivFun
  let B := e.toLinearMap.comp V.mkQ
  choose z hz using fun i ↦ integral_equation R ((LinearMap.proj i).comp B)
  obtain ⟨T, hT⟩ := (Set.finite_range fun i ↦ ∑ j, v (z i j) * C j).bddAbove
  refine ⟨T, fun t ht ht' x y hx hy h ↦ ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← e.map_eq_zero_iff]
  funext i
  apply (hz i y).mpr
  apply equation_of_congruence v (z i) C D ht (lt_of_le_of_lt (hT ⟨i, rfl⟩) ht') x y _ hy h
  apply (hz i x).mp
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply] at hx
  unfold B
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero, map_zero]

end HilbertianFields.IntegralSpecialization
