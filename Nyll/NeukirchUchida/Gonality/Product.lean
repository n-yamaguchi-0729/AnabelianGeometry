/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Coordinate
public import Nyll.NeukirchUchida.Horizontal.NormInterpolation

/-! # Degree estimates for products over an embedding fiber -/

public section

namespace Nyll.NeukirchUchida.Gonality

open AlgebraicCurve AlgebraicCurve.Divisor IntermediateField Module Horizontal

variable {k F R M I : Type*} [Field k] [Field F] [Field R] [Field M]
    [Algebra k F] [Algebra k R] [Algebra k M] [Algebra F R] [Algebra F M]
    [IsScalarTower k F R] [IsScalarTower k F M] [FiniteDimensional F M]
    [IsCurveOver k M] [FiniteDimensional k (LSpace (0 : Divisor k M))]
    {z : R}

private theorem height_embedding (f : R →ₐ[F] M)
    (hz : Transcendental k z) [FiniteDimensional k⟮z⟯ R] :
    height k (f z) * finrank F R = (finrank k⟮z⟯ R : ℤ) * finrank F M := by
  let : Algebra R M := f.toRingHom.toAlgebra
  have : IsScalarTower F R M := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : IsScalarTower k R M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((f.restrictScalars k).commutes x).symm
  have : FiniteDimensional R M := FiniteDimensional.right F R M
  change height k (algebraMap R M z) * _ = _
  rw [height_map hz, ← finrank_mul_finrank F R M, Nat.cast_mul, Nat.cast_mul]
  ring

omit [FiniteDimensional k (LSpace (0 : Divisor k M))] in
private theorem height_const_sub_le (n : ℕ) (x : M) :
    height k ((n : M) - x) ≤ height k x := by
  have he : polePart k (n : M) = 0 := by
    ext w
    rw [polePart_apply, w.ord_natCast, neg_zero, max_self, zero_apply]
  simpa only [height, he, map_zero, zero_add] using height_sub k (n : M) x

variable [Fintype I]

/-- A sufficiently small family of conjugates gives a product of height
strictly below one eighth of the degree of the rational cover. -/
theorem small_product [FiniteDimensional F R] (f : I → R →ₐ[F] M) (i₀ : I)
    (hz : Transcendental k z) [FiniteDimensional k⟮z⟯ R]
    (hc : 8 * finrank k⟮z⟯ R * Fintype.card I < finrank F R) (n : ℕ) :
    8 * height k (∏ i, ((n : M) - f i z)) < finrank F M := by
  have hp : (0 : ℤ) < finrank F R := Nat.cast_pos.mpr finrank_pos
  have he (i : I) : height k (f i z) = height k (f i₀ z) :=
    mul_right_cancel₀ hp.ne' ((height_embedding (f i) hz).trans (height_embedding (f i₀) hz).symm)
  have hb := height_prod k Finset.univ (fun i ↦ (n : M) - f i z) (m := height k (f i₀ z))
    (fun i _ ↦ (height_const_sub_le _ _).trans_eq (he i))
  rw [Finset.card_univ] at hb
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by decide : (0 : ℤ) ≤ 8))
  apply (mul_lt_mul_iff_of_pos_right hp).mp
  calc
    _ = 8 * Fintype.card I * (height k (f i₀ z) * finrank F R) := by ring
    _ = ((8 : ℤ) * finrank k⟮z⟯ R * Fintype.card I) * finrank F M := by
      rw [height_embedding _ hz]
      ring
    _ < (finrank F R : ℤ) * finrank F M :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hc) (Nat.cast_pos.mpr finrank_pos)
    _ = _ := mul_comm _ _

omit [IsCurveOver k M] [FiniteDimensional k (LSpace (0 : Divisor k M))] in
/-- If all integral translates yield algebraic products, the original
coordinate is algebraic by interpolation. -/
theorem algebraic_of_products [CharZero k] (f : I → M)
    (h : ∀ n : ℕ, IsAlgebraic k (∏ i, ((n : M) - f i))) (i : I) :
    IsAlgebraic k (f i) := by
  have he (n : ℕ) : ∃ a : algebraicClosure k M, algebraMap _ M a = ∏ j, ((n : M) - f j) :=
    ⟨⟨_, mem_algebraicClosure_iff.mpr (h n)⟩, rfl⟩
  exact (degree_of_products (algebraicClosure k M) f he i).1.isAlgebraic.restrictScalars k

end Nyll.NeukirchUchida.Gonality
