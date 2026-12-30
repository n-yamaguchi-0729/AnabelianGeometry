/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PerfectPoints
public import Mathlib.Algebra.Polynomial.Roots

/-! # Aperiodic points for Frobenius and the constant field -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Polynomial IntermediateField

variable {A B : Type*} [Field A] [Field B] {p : ℕ}
    {a b c x y z : A}

/-- Aperiodic points have no repetitions in their forward orbit. -/
def Aperiodic (p : ℕ) (x : A) : Prop := Function.Injective fun i : ℕ ↦ x ^ p ^ i

/-- A repeated Frobenius power puts the element in a finite set, and so
bounds its images under arbitrary field isomorphisms. -/
theorem finite_images_of_periodic [hp : Fact p.Prime] {u : B} (h : ¬ Aperiodic p u) :
    (Set.range fun e : B ≃+* A ↦ e u).Finite := by
  unfold Aperiodic Function.Injective at h
  push Not at h
  obtain ⟨i, j, he, hij⟩ := h
  have hn : (X : A[X]) ^ p ^ i - X ^ p ^ j ≠ 0 := by
    intro heq
    apply hij
    apply Nat.pow_right_injective hp.out.two_le
    simpa only [natDegree_X_pow] using congrArg natDegree (sub_eq_zero.mp heq)
  apply (finite_setOfPred_isRoot hn).subset
  rintro _ ⟨e, rfl⟩
  rw [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_pow, eval_pow, eval_X,
    ← map_pow, ← map_pow, he, sub_self]

theorem Aperiodic.map {u : B} (hu : Aperiodic p u) (e : B ≃+* A) :
    Aperiodic p (e u) := by
  intro i j he
  apply hu
  exact e.injective (by rw [map_pow, map_pow]; exact he)

theorem Aperiodic.transcendental (k : Type*) [Field k] [Finite k] [Algebra k A]
    (ha : Aperiodic p a) : Transcendental k a := by
  intro h
  have := adjoin.finiteDimensional h.isIntegral
  have : Finite k⟮a⟯ := Module.finite_of_finite k
  exact Set.infinite_range_of_injective ha
    ((Set.finite_range (Subtype.val : k⟮a⟯ → A)).subset (by
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, pow_mem (mem_adjoin_simple_self k a) (p ^ i)⟩, rfl⟩))

theorem Aperiodic.neg [Fact p.Prime] [CharP A p] (ha : Aperiodic p a) : Aperiodic p (-a) := by
  intro i j h
  change (-a) ^ p ^ i = (-a) ^ p ^ j at h
  rw [← iterateFrobenius_def, ← iterateFrobenius_def, map_neg, map_neg] at h
  exact ha (neg_injective h)

theorem Aperiodic.related (ha : Aperiodic p a) (h : Related p a b) : Aperiodic p b := by
  obtain ⟨m, n, he⟩ := h
  intro i j hij
  have heq : a ^ p ^ (m + i) = a ^ p ^ (m + j) := by
    rw [pow_add, pow_add, pow_mul, pow_mul, he, pow_right_comm b _ (p ^ i),
      pow_right_comm b (p ^ n) (p ^ j)]
    exact congrArg (· ^ p ^ n) hij
  exact Nat.add_left_cancel (ha heq)

theorem Aperiodic.exists_of_infinite (k F : Type*) [Field k] [Finite k] [Field F]
    [Algebra k F] [Algebra.EssFiniteType k F] [Infinite F] (p : ℕ) [h : Fact p.Prime] :
    ∃ u : F, Aperiodic p u := by
  obtain ⟨a, ha⟩ : ∃ a : F, Transcendental k a := by
    by_contra! hf
    have : Algebra.IsAlgebraic k F := ⟨hf⟩
    have : Module.Finite k F := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have : Finite F := Module.finite_of_finite k
    exact not_finite F
  obtain ⟨v, hv⟩ := exists_order ha
  refine ⟨a, fun {i j} he ↦ ?_⟩
  change a ^ p ^ i = a ^ p ^ j at he
  have heq : WithZero.log (v (a ^ p ^ i)) = WithZero.log (v (a ^ p ^ j)) := by rw [he]
  rw [map_pow, map_pow, WithZero.log_pow, WithZero.log_pow,
    nsmul_eq_mul, nsmul_eq_mul] at heq
  exact Nat.pow_right_injective h.out.two_le (Int.ofNat_inj.mp (mul_right_cancel₀ hv heq))

end Nyll.NeukirchUchida.Positive
