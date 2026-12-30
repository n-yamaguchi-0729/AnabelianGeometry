/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Height
public import Nyll.AlgebraicCurves.Places.Ramification.StabilizerEvaluation

/-! # Heights and fixed points of curve automorphisms -/

public section

universe u

open AlgebraicCurve AlgebraicCurve.Divisor

namespace Nyll.NeukirchUchida.Gonality

variable {k : Type u} {M : Type*} [Field k] [Field M] [Algebra k M] [IsCurveOver k M]

/-- The degree of the pole divisor is invariant under constant-preserving
automorphisms. -/
theorem height_aut (g : Gal(M/k)) (x : M) : height k (g x) = height k x := by
  have he : polePart k (g x) = g • polePart k x := by
    ext w
    obtain ⟨v, rfl⟩ : ∃ v : Place k M, g • v = w := ⟨g⁻¹ • w, smul_inv_smul _ _⟩
    rw [Divisor.smul_apply_smul, polePart_apply, polePart_apply, Place.ord_smul]
  rw [height, he, Divisor.degree_smul]
  rfl

/-- If every zero of a parameter is a rational place fixed by a given
automorphism, each such zero is either a pole of a moved function or
a zero of its difference with its conjugate. This bounds the parameter
degree in terms of the function degree and the maximum multiplicity. -/
theorem height_le_of_fixed_zeros {F : Type*} [Field F] [Algebra k F] [Algebra F M]
    [IsScalarTower k F M] {a x : M} (ha : a ≠ 0) {g : Gal(M/F)} (hx : g x ≠ x) {n : ℕ}
    (h : ∀ w : Place k M, 0 < w.ord a → w.ord a ≤ n ∧ w.IsRational ∧
      SemilinearAut.ofAlgAut (g.restrictScalars k) • w = w) :
    height k a ≤ 3 * n * height k x := by
  let y := x - g x
  have hy : y ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have he : polePart k a⁻¹ ≤ n • (polePart k x + polePart k y⁻¹) := by
    intro w
    simp only [_root_.smul_apply, add_apply, polePart_apply, w.ord_inv, neg_neg, nsmul_eq_mul]
    by_cases hw : 0 < w.ord a
    · obtain ⟨hn, hr, hg⟩ := h w hw
      have h₁ : 0 ≤ w.ord x → 0 < w.ord y :=
        fun ho ↦ Place.ord_sub_pos_of_mem_stabilizer hr (g := g) hg ho hy
      rw [max_eq_right hw.le]
      exact hn.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega))
    rw [max_eq_left (le_of_not_gt hw)]
    exact mul_nonneg (Nat.cast_nonneg _) (by omega)
  have hh := degree_nonneg_of_nonneg (sub_nonneg.mpr he)
  rw [map_sub, sub_nonneg, map_nsmul, map_add, nsmul_eq_mul] at hh
  change height k a⁻¹ ≤ n * (height k x + height k y⁻¹) at hh
  rw [height_inv k _ ha, height_inv k _ hy] at hh
  have hs := height_sub k x (g x)
  have hg : height k (g x) = height k x := height_aut (g.restrictScalars k) x
  rw [hg] at hs
  exact hh.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hs)
    (Nat.cast_nonneg n)).trans_eq (by ring))

end Nyll.NeukirchUchida.Gonality
