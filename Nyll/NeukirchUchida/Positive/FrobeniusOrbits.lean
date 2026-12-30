/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Fermat
public import Nyll.NeukirchUchida.Positive.PowerSeparation

/-! # Finitely many Frobenius orbits of Fermat points -/

public section

namespace Nyll.NeukirchUchida.Positive

open WithZero

namespace Fermat

variable {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

private theorem primitive_of_order (v : F →* ℤᵐ⁰) {x y : F}
    (h : x ^ (p ^ 2 + 1) + y ^ (p ^ 2 + 1) = 1) (hx : log (v x) ≠ 0) :
    ∃ a b : F, (a ^ (p ^ 2 + 1) + b ^ (p ^ 2 + 1) = 1 ∧
      ¬ ∃ u w : F, u ^ (p ^ 2) = a ∧ w ^ (p ^ 2) = b) ∧ ∃ j : ℕ, a ^ p ^ j = x := by
  induction hm : (log (v x)).natAbs using Nat.strong_induction_on generalizing x y with
  | ind m ih =>
    by_cases he : ∃ a b : F, a ^ (p ^ 2) = x ∧ b ^ (p ^ 2) = y
    · obtain ⟨a, b, rfl, rfl⟩ := he
      rw [map_pow, log_pow, nsmul_eq_mul] at hx hm
      have ha := right_ne_zero_of_mul hx
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hm
      have hlt : (log (v a)).natAbs < m := by
        rw [← hm]
        exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr ha)
          (one_lt_pow₀ hp.out.one_lt (by decide : (2 : ℕ) ≠ 0))
      have hf : a ^ (p ^ 2 + 1) + b ^ (p ^ 2 + 1) = 1 := by
        apply iterateFrobenius_inj F p 2
        rw [map_one, map_add, map_pow, map_pow, iterateFrobenius_def, iterateFrobenius_def]
        exact h
      obtain ⟨u, w, hu, j, hj⟩ := ih _ hlt hf ha rfl
      exact ⟨u, w, hu, j + 2, by rw [pow_add, pow_mul, hj]⟩
    exact ⟨x, y, ⟨h, he⟩, 0, by rw [pow_zero, pow_one]⟩

/-- Finitely many first coordinates suffice up to nonnegative powers of
Frobenius. A nonconstant coordinate cannot have unbounded root depth. -/
theorem finite_orbits (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    ∃ s : Set F, s.Finite ∧ ∀ x y : F, x ^ (p ^ 2 + 1) + y ^ (p ^ 2 + 1) = 1 →
      ∃ a ∈ s, ∃ j : ℕ, a ^ p ^ j = x := by
  have : Finite (algebraicClosure k F) := FieldTheory.finite_algebraicClosure_of_finite_base k F
  have hf : Set.Finite (algebraicClosure k F : Set F) := Set.finite_coe_iff.mp this
  refine ⟨_, hf.union (finite_primitive k F p), fun x y h ↦ ?_⟩
  by_cases hx : IsAlgebraic k x
  · exact ⟨x, Or.inl (mem_algebraicClosure_iff.mpr hx), 0, by rw [pow_zero, pow_one]⟩
  obtain ⟨v, hv⟩ := exists_order (show Transcendental k x from hx)
  obtain ⟨a, b, ha, he⟩ := primitive_of_order v h hv
  exact ⟨a, Or.inr ⟨b, ha⟩, he⟩

end Fermat

end Nyll.NeukirchUchida.Positive
