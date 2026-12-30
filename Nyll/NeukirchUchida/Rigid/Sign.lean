/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Exception
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.Data.ZMod.Basic

/-!
# The signs of square roots

An element of the absolute Galois group determines an additive character
on the square classes. It kills signs if it fixes a square root of minus
one. Values are computed on arbitrary lifts.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Rigid

variable {K A : Type*} [Field K] [Field A] [Algebra K A]

/-- The square class character of an automorphism, with value zero at zero. -/
noncomputable def squareCharacter (σ : Gal(A/K)) (x : K) : ZMod 2 := by
  classical
  exact if ∀ u : A, u ^ 2 = algebraMap K A x → σ u = u then 0 else 1

theorem squareCharacter_zero_iff (σ : Gal(A/K)) {x : K} {u : A}
    (hu : u ^ 2 = algebraMap K A x) :
    squareCharacter σ x = 0 ↔ σ u = u := by
  classical
  simp only [squareCharacter, ite_eq_left_iff, one_ne_zero, imp_false, not_not]
  refine ⟨fun h ↦ h u hu, fun h v hv ↦ ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hv.trans hu.symm) with rfl | rfl
  · exact h
  · rw [map_neg, h]

private def signValue (A : Type*) [Field A] (i : ZMod 2) : A :=
  if i = 0 then 1 else -1

private theorem zero_or_one (i : ZMod 2) : i = 0 ∨ i = 1 := by
  revert i
  decide

private theorem signValue_add (i j : ZMod 2) :
    signValue A (i + j) = signValue A i * signValue A j := by
  rcases zero_or_one i with rfl | rfl <;> rcases zero_or_one j with rfl | rfl <;>
    simp only [signValue, add_zero, ↓reduceIte, mul_one, zero_add, one_ne_zero, mul_neg,
      show (1 : ZMod 2) + 1 = 0 by decide, neg_neg]

private theorem signValue_injective [CharZero A] : Function.Injective (signValue A) := by
  have h : (1 : A) ≠ -1 := fun e ↦ units_ne_neg_self (1 : Aˣ) (Units.ext e)
  intro i j
  rcases zero_or_one i with rfl | rfl <;> rcases zero_or_one j with rfl | rfl <;>
    simp only [signValue, ↓reduceIte, imp_self, one_ne_zero, h, zero_ne_one, h.symm]

private theorem action (σ : Gal(A/K)) {x : K} {u : A} (hu : u ^ 2 = algebraMap K A x) :
    σ u = signValue A (squareCharacter σ x) * u := by
  have he : σ u ^ 2 = u ^ 2 := by rw [← map_pow, hu, σ.commutes]
  unfold signValue
  split
  next h => rw [one_mul]; exact (squareCharacter_zero_iff σ hu).mp h
  next h =>
    rw [neg_one_mul]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left
      (mt (squareCharacter_zero_iff σ hu).mpr h)

variable [CharZero K] [IsAlgClosure K A]

theorem squareCharacter_product (σ τ : Gal(A/K)) (x : K) :
    squareCharacter (σ * τ) x = squareCharacter σ x + squareCharacter τ x := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A x) (by decide : 0 < 2)
  by_cases h : u = 0
  · subst u
    have e (g : Gal(A/K)) := (squareCharacter_zero_iff g hu).mpr (map_zero g)
    rw [e, e, e, zero_add]
  apply signValue_injective (A := A)
  apply mul_right_cancel₀ h
  have hfix (i : ZMod 2) : σ (signValue A i) = signValue A i := by
    unfold signValue
    split <;> simp only [map_one, map_neg]
  rw [← action _ hu, AlgEquiv.mul_apply, action τ hu, map_mul, hfix, action σ hu,
    signValue_add, mul_left_comm, mul_assoc]

/-- The character respects multiplication and ignores signs if the fourth roots
of unity are fixed. -/
theorem squareCharacter_isLog (σ : Gal(A/K)) (hi : ∀ z : A, z ^ 2 = -1 → σ z = z) :
    IsLog (squareCharacter σ) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have hm {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
      squareCharacter σ (x * y) = squareCharacter σ x + squareCharacter σ y := by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A x) (by decide : 0 < 2)
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K A y) (by decide : 0 < 2)
    have he : (u * v) ^ 2 = algebraMap K A (x * y) := by rw [mul_pow, hu, hv, map_mul]
    have hn : u * v ≠ 0 := fun h ↦ (map_ne_zero (algebraMap K A)).mpr (mul_ne_zero hx hy)
      (by rw [← he, h, zero_pow two_ne_zero])
    apply signValue_injective (A := A)
    apply mul_right_cancel₀ hn
    rw [← action _ he, map_mul, action σ hu, action σ hv, signValue_add, mul_mul_mul_comm]
  have h₀ : squareCharacter σ 0 = 0 :=
    (squareCharacter_zero_iff σ (u := 0) (by simp only [ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, map_zero])).mpr (map_zero σ)
  refine ⟨h₀, fun x ↦ ?_, hm⟩
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  obtain ⟨i, hi'⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : A) (by decide : 0 < 2)
  have h : squareCharacter σ (-1) = 0 :=
    (squareCharacter_zero_iff σ (u := i) (by rw [hi', map_neg, map_one])).mpr (hi i hi')
  rw [← neg_one_mul, hm (neg_ne_zero.mpr one_ne_zero) hx, h, zero_add]

end Nyll.NeukirchUchida.Rigid
