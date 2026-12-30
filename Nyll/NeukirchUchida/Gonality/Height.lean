/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeEqFinrankAdjoinEqMaxNegOrd
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.FiniteDimensionalLSpaceZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncPlaceRatFuncTower

/-! # Heights on a curve and differences of functions -/

@[expose] public section

namespace Nyll.NeukirchUchida.Gonality

open AlgebraicCurve AlgebraicCurve.Divisor IntermediateField Module

variable (C : Type*) {M : Type*} [Field C] [Field M] [Algebra C M] [IsCurveOver C M]

/-- The degree of the pole divisor, with height zero at zero. -/
noncomputable def height (x : M) : ℤ := degree (polePart C x)

variable {C}

private theorem monotone_degree {D E : Divisor C M} (h : D ≤ E) : degree D ≤ degree E := by
  have he := degree_nonneg_of_nonneg (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at he

variable (C)

omit [IsCurveOver C M] in
private theorem ord_neg (w : Place C M) (x : M) : w.ord (-x) = w.ord x := by
  simpa only [neg_smul, one_smul] using
    w.ord_smul_of_ne_zero (neg_ne_zero.mpr (one_ne_zero (α := C))) x

theorem height_sub (x y : M) : height C (x - y) ≤ height C x + height C y := by
  unfold height
  rw [← map_add]
  apply monotone_degree
  intro w
  simp only [add_apply, polePart_apply, sub_eq_add_neg]
  by_cases hx : x = 0
  · rw [hx, zero_add, w.ord_zero, ord_neg]
    omega
  by_cases hy : y = 0
  · rw [hy, neg_zero, add_zero, w.ord_zero]
    omega
  by_cases h : x + -y = 0
  · rw [h, w.ord_zero]
    omega
  have he := w.min_ord_le_ord_add hx (neg_ne_zero.mpr hy) h
  rw [ord_neg] at he
  omega

theorem height_mul (x y : M) : height C (x * y) ≤ height C x + height C y := by
  unfold height
  rw [← map_add]
  apply monotone_degree
  intro w
  simp only [add_apply, polePart_apply]
  by_cases hx : x = 0
  · rw [hx, zero_mul]
    omega
  by_cases hy : y = 0
  · rw [hy, mul_zero]
    omega
  rw [w.ord_mul hx hy]
  omega

theorem height_prod {ι : Type*} (s : Finset ι) (f : ι → M) {m : ℤ}
    (h : ∀ i ∈ s, height C (f i) ≤ m) : height C (∏ i ∈ s, f i) ≤ s.card * m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : polePart C (1 : M) = 0 := by
      ext w
      rw [polePart_apply, w.ord_one, neg_zero, max_self, zero_apply]
    simp only [Finset.prod_empty, height, he, map_zero, Finset.card_empty, Nat.cast_zero, zero_mul,
      le_refl]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact (height_mul C _ _).trans (add_le_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem height_inv (x : M) (hx : x ≠ 0) : height C x⁻¹ = height C x := by
  obtain ⟨D, hD, hd⟩ := HasPrincipalDivisors.exists_divisor (K := C) x hx
  have he : polePart C x⁻¹ = D + polePart C x := by
    ext w
    rw [polePart_apply, add_apply, polePart_apply, w.ord_inv, hD]
    omega
  rw [height, he, map_add, hd, zero_add]
  rfl

/-- An order at least half that of the parameter, in absolute value,
bounds the degree of the parameter by the height of the function. -/
theorem height_le_of_orders {a f : M} (ha : a ≠ 0) (hf : f ≠ 0)
    (h : ∀ w : Place C M, 0 < w.ord a → w.ord a ≤ 2 * |w.ord f|) :
    height C a ≤ 4 * height C f := by
  have he : polePart C a⁻¹ ≤ 2 • (polePart C f + polePart C f⁻¹) := by
    intro w
    simp only [_root_.smul_apply, add_apply, polePart_apply, w.ord_inv, nsmul_eq_mul,
      Nat.cast_ofNat]
    by_cases hp : 0 < w.ord a
    · have := h w hp
      rw [abs_eq_max_neg] at this
      omega
    omega
  have hh := monotone_degree he
  rw [map_nsmul, map_add, nsmul_eq_mul, Nat.cast_ofNat] at hh
  change height C a⁻¹ ≤ 2 * (height C f + height C f⁻¹) at hh
  rw [height_inv C _ ha, height_inv C _ hf] at hh
  omega

end Nyll.NeukirchUchida.Gonality
