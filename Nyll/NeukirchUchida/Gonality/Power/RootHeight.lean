/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Coordinate
public import Mathlib.FieldTheory.Normal.Closure

/-! # Controlling the height of a minimal polynomial specialization -/

public section

universe u

open AlgebraicCurve IntermediateField Module

namespace Nyll.NeukirchUchida.Gonality

private theorem height_multiset {k : Type u} {M : Type*} [Field k] [Field M] [Algebra k M]
    [IsCurveOver k M] (s : Multiset M) (f : M → M) (d : ℕ) (m : ℤ)
    (h : ∀ a ∈ s, height k (f a) * d ≤ m) :
    height k (s.map f).prod * d ≤ (s.card : ℤ) * m := by
  induction s using Multiset.induction_on with
  | empty =>
    have hz := height_prod k (∅ : Finset Unit) (fun _ ↦ (1 : M)) (m := 0)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    rw [Finset.prod_empty, mul_zero] at hz
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.cast_zero, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hz (Nat.cast_nonneg _)
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    refine (mul_le_mul_of_nonneg_right (height_mul k _ _) (Nat.cast_nonneg d)).trans ?_
    rw [add_mul]
    exact add_le_add (h a (Multiset.mem_cons_self _ _))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

variable {k : Type u} {E R M : Type*} [Field k] [Field E] [Field R] [Field M]
    [Algebra k E] [Algebra k R] [Algebra k M] [Algebra E R] [Algebra E M]
    [IsScalarTower k E R] [IsScalarTower k E M] [FiniteDimensional E R] [FiniteDimensional E M]
    [IsCurveOver k M] [FiniteDimensional k (LSpace (0 : Divisor k M))]

private theorem height_shifted_embedding (f : R →ₐ[E] M) {z : R} (hz : Transcendental k z)
    [FiniteDimensional k⟮z⟯ R] (c : k) :
    height k (algebraMap k M c - f z) * finrank E R ≤ (finrank k⟮z⟯ R : ℤ) * finrank E M := by
  let : Algebra R M := f.toRingHom.toAlgebra
  have : IsScalarTower E R M := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : IsScalarTower k R M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ ((f.restrictScalars k).commutes x).symm
  have : FiniteDimensional R M := FiniteDimensional.right E R M
  have he : AlgebraicCurve.Divisor.polePart k (algebraMap k M c) = 0 := by
    ext w
    rw [Divisor.polePart_apply, w.ord_algebraMap, neg_zero, max_self, zero_apply]
  have h := height_sub k (algebraMap k M c) (f z)
  have h₀ : height k (algebraMap k M c) = 0 := by rw [height, he, map_zero]
  rw [h₀, zero_add] at h
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq ?_
  change height k (algebraMap R M z) * _ = _
  rw [height_map hz, ← finrank_mul_finrank E R M, Nat.cast_mul, Nat.cast_mul]
  ring

/-- A specialization of a minimal polynomial is the product of shifted
roots with multiplicities. This estimate includes inseparable extensions. -/
theorem height_minpoly_eval [h : IsNormalClosure E R M] {z : R} (hz : Transcendental k z)
    [FiniteDimensional k⟮z⟯ R] (c : k) :
    height k (algebraMap E M ((minpoly E z).eval (algebraMap k E c))) ≤
      (finrank k⟮z⟯ R : ℤ) * finrank E M := by
  let s := (minpoly E z).aroots M
  have hi := Algebra.IsIntegral.isIntegral (R := E) z
  have he : algebraMap E M ((minpoly E z).eval (algebraMap k E c)) =
      (s.map (algebraMap k M c - ·)).prod := by
    rw [← Polynomial.eval_map_apply, ← IsScalarTower.algebraMap_apply]
    exact (h.splits z).eval_eq_prod_roots_of_monic ((minpoly.monic hi).map _) _
  have ha : s.card ≤ finrank E R := by
    change ((minpoly E z).map (algebraMap E M)).roots.card ≤ _
    rw [← (h.splits z).natDegree_eq_card_roots, Polynomial.natDegree_map, ← adjoin.finrank hi]
    rw [← IntermediateField.finrank_top' (F := E) (E := R)]
    exact finrank_le_of_le_right le_top
  rw [he]
  have hp : (0 : ℤ) < finrank E R := Nat.cast_pos.mpr finrank_pos
  apply (mul_le_mul_iff_of_pos_right hp).mp
  refine (height_multiset s _ _ ((finrank k⟮z⟯ R : ℤ) * finrank E M) ?_).trans ?_
  · intro x hx
    obtain ⟨f, rfl⟩ := exists_algHom_of_splits_of_aeval
      (fun r ↦ ⟨Algebra.IsIntegral.isIntegral r, h.splits r⟩) (Polynomial.mem_aroots.mp hx).2
    exact height_shifted_embedding f hz c
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _))

end Nyll.NeukirchUchida.Gonality
