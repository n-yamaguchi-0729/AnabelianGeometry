/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Rigidity.Powers
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Iteration of the uniform commutator bound -/

public section

namespace Nyll.NeukirchUchida.Local.Rigidity

open IntermediateField IsUltrametricDist

variable {K A : Type*} [Field K] [NontriviallyNormedField A] [IsUltrametricDist A]
    [Algebra K A] [IsGalois K A]
    {f : A →+ A} {C ρ θ : ℝ}

variable {p : ℕ}

/-- Each use of the uniform estimate on the commutators themselves
gives one additional factor on all integral scalars in mixed characteristic. -/
theorem Gain.step [IsSepClosed A] [NeZero (p : A)]
    (h : Gain K A ρ) (hρ : 0 ≤ ρ) (hp : ‖(p : A)‖ ≤ ρ)
    (hf : LocallyEquivariant K f) (hC : 0 ≤ C)
    (hb : ∀ a : A, ‖a‖ ≤ 1 → ∀ y, ‖commutatorMap f a y‖ ≤ C * ‖y‖)
    (a : A) (ha : ‖a‖ ≤ 1) (y : A) :
    ‖commutatorMap f a y‖ ≤ ρ * C * ‖y‖ := by
  have hp₀ : p ≠ 0 := by
    intro e
    exact NeZero.ne (p : A) (by rw [e, Nat.cast_zero])
  obtain ⟨c, rfl⟩ := IsSepClosed.exists_pow_nat_eq a p
  have hc : ‖c‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hp₀ zero_le_one
    rwa [one_pow, ← norm_pow]
  have hh := h _ C (hf.commutator c) hC (hb c hc)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp₀
  have ht := commutator_pow_error f c y hc (mul_nonneg (mul_nonneg hρ hC) (norm_nonneg y))
    (fun b h' ↦ hh b h' y) m
  rw [hm]
  have hd : ‖((m + 1 : ℕ) : A) * c ^ m * commutatorMap f c y‖ ≤ ρ * C * ‖y‖ := by
    rw [norm_mul, norm_mul, norm_pow]
    rw [hm] at hp
    rw [mul_assoc ρ]
    exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg c) hc)).trans hp) (hb c hc y) (norm_nonneg _) hρ
  simpa only [sub_add_cancel] using error_add ht hd

/-- Iteration drives the commutator norm to zero. -/
theorem Gain.vanish [IsSepClosed A] [NeZero (p : A)]
    (h : Gain K A ρ) (hρ : 0 ≤ ρ) (hlt : ρ < 1) (hp : ‖(p : A)‖ ≤ ρ)
    (hf : LocallyEquivariant K f) (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C * ‖x‖)
    (a : A) (ha : ‖a‖ ≤ 1) (y : A) :
    commutatorMap f a y = 0 := by
  have hpow (n : ℕ) : ∀ a : A, ‖a‖ ≤ 1 → ∀ y,
      ‖commutatorMap f a y‖ ≤ ρ ^ (n + 1) * C * ‖y‖ := by
    induction n with
    | zero =>
      rw [zero_add, pow_one]
      exact h f C hf hC hb
    | succ n ih =>
      rw [pow_succ' ρ (n + 1), mul_assoc ρ]
      exact h.step hρ hp hf (mul_nonneg (pow_nonneg hρ _) hC) ih
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hlt).mul_const ρ).mul_const C).mul_const
    ‖y‖
  rw [zero_mul, zero_mul, zero_mul] at ht
  apply ge_of_tendsto ht
  exact Filter.Eventually.of_forall fun n ↦ by simpa only [pow_succ] using hpow n a ha y

end Nyll.NeukirchUchida.Local.Rigidity
