/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteConstantsInClosure
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusFixed
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Dynamics.FixedPoints.Basic

/-! # Moving scalar values with prime-to-characteristic period -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter

variable (k K : Type*) [Field k] [Fintype k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Algebra.IsAlgebraic k K] {p : ℕ}

local notation "σ" => FiniteField.frobeniusAlgEquivOfAlgebraic k K

/-- There are infinitely many scalars of Frobenius period prime to p. -/
theorem infinite_coprime_period_scalars (hp : p.Prime) :
    Set.Infinite {a : K | ∃ n : ℕ, p.Coprime n ∧ (σ ^ n) a = a} := by
  let S := {a : K | ∃ n : ℕ, p.Coprime n ∧ (σ ^ n) a = a}
  intro hs
  have : Finite S := hs.to_subtype
  let n := p * Nat.card S + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have hn : p.Coprime n := (Nat.coprime_mul_left_add_right _ _ _).mpr (Nat.coprime_one_right _)
  let E := FunctionField.finiteConstantsInClosure k K n
  have : Finite E := FunctionField.finite_finiteConstantsInClosure k K n
  let : Fintype E := Fintype.ofFinite E
  have hc : Fintype.card E = Fintype.card k ^ n := by
    rw [Module.card_eq_pow_finrank (K := k), FunctionField.finrank_finiteConstantsInClosure]
  have hv (a : E) : (a : K) ∈ S := by
    refine ⟨n, hn, ?_⟩
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ← hc]
    exact (map_pow (algebraMap E K) a _).symm.trans
      (congrArg (algebraMap E K) (FiniteField.pow_card a))
  let f (a : E) : S := ⟨a, hv a⟩
  have he : Function.Injective f := by
    intro x y h
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv
  have hle := Nat.card_le_card_of_injective f he
  rw [Nat.card_eq_fintype_card, hc] at hle
  have hlt : n < Fintype.card k ^ n := Nat.lt_pow_self Fintype.one_lt_card
  exact ((Nat.lt_succ_of_le (Nat.le_mul_of_pos_left (Nat.card S) hp.pos)).trans hlt).not_ge hle

/-- After any specified positive change of constant field, a moving
scalar of prime-to-p period can avoid every prescribed finite set. -/
theorem exists_moving_coprime_scalar (hp : p.Prime) {r : ℕ} (hr : r ≠ 0)
    {B : K → Prop} (hb : ∀ᶠ a in cofinite, B a) :
    ∃ (a : K) (n : ℕ), B a ∧ p.Coprime n ∧ (σ ^ (r * n)) a = a ∧ (σ ^ r) a ≠ a := by
  have ht : Set.Finite {a : K | (σ ^ r) a = a} :=
    Set.finite_coe_iff.mp (FiniteField.finite_fixed_frobenius_pow k K r hr)
  have hf : Set.Finite {a : K | ¬ B a} := eventually_cofinite.mp hb
  obtain ⟨a, ⟨n, hn, ha⟩, h⟩ :=
    (infinite_coprime_period_scalars k K hp).exists_notMem_finite (hf.union ht)
  refine ⟨a, n, of_not_not (fun e => h (.inl e)), hn, ?_, fun e => h (.inr e)⟩
  rw [Nat.mul_comm, pow_mul]
  rw [AlgEquiv.coe_pow]
  exact (show Function.IsFixedPt (σ ^ n : K ≃ₐ[k] K) a from ha).iterate r

end AlgebraicCurve.Divisor.ThetaCycle
