/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Period
public import Nyll.NeukirchUchida.Positive.Tame.Pair

/-! # Cyclotomic action of an expanding pair -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {σ τ : Gal(A/K)}
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {q : ℕ} [IsAlgClosure K A]

namespace PowerPair

/-- The second element acts trivially on the entire tower. -/
theorem fixes (h : PowerPair ℓ σ τ q) (ho : Odd ℓ) (n : ℕ) : Fixes τ (ℓ ^ n) := by
  have hn : q < ℓ ^ q := Nat.lt_pow_self hℓ.out.one_lt
  have ha : ¬q ≡ 1 [MOD ℓ ^ q] :=
    fun e ↦ h.large.ne' (e.eq_of_lt_of_lt hn (h.large.trans hn))
  refine (PowerCongruence.of_eq h.conjugate).fixes_tower hℓ.out ha
    (h.primary.fixes_prime hℓ.out) (fun e ↦ ?_) n
  rw [e] at ho
  exact False.elim ((by decide : ¬Odd 2) ho)

variable [NeZero (ℓ : A)]

/-- A sufficiently high cyclotomic level is moved by the conjugator
if it fixes the specified prime radical's ℓ-th power. -/
theorem moves (h : PowerPair ℓ σ τ q) (ho : Odd ℓ) {u : A}
    (hs : σ (u ^ ℓ) = u ^ ℓ) (ht : τ (u ^ ℓ) = u ^ ℓ) (hu : τ u ≠ u) :
    ∃ n : ℕ, ¬Fixes σ (ℓ ^ n) := by
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have he : ∀ z : A, z ^ ℓ ^ (q + 1) = 1 → σ z = z ^ q :=
    (PowerCongruence.of_eq h.conjugate).cyclotomic hℓ.out (h.fixes ho _) hs ht hu
  obtain ⟨ζ, hζ⟩ := primitive_power (ℓ := ℓ) A (q + 1)
  have hn : q < ℓ ^ (q + 1) := (Nat.lt_succ_self _).trans (Nat.lt_pow_self hℓ.out.one_lt)
  refine ⟨q + 1, fun hf ↦ h.large.ne' (hζ.pow_inj hn (h.large.trans hn) ?_)⟩
  rw [← he _ hζ.pow_eq_one, hf _ hζ.pow_eq_one, pow_one]

end PowerPair

omit hℓ [IsAlgClosure K A] in
/-- At the first nontrivial cyclotomic level there is a moved radical
with a fixed ℓ-th power. -/
theorem first_moved (h : ∃ n : ℕ, ¬Fixes σ (ℓ ^ n)) :
    ∃ (r : ℕ) (z : A), (z ^ ℓ) ^ (ℓ ^ r) = 1 ∧ σ (z ^ ℓ) = z ^ ℓ ∧ σ z ≠ z := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n with
  | zero =>
    exfalso
    apply hn
    intro z hz
    rw [pow_zero, pow_one] at hz
    rw [hz, map_one]
  | succ n ih =>
    by_cases hf : Fixes σ (ℓ ^ n)
    · unfold Fixes at hn
      push Not at hn
      obtain ⟨z, hz, he⟩ := hn
      rw [pow_succ', pow_mul] at hz
      exact ⟨n, z, hz, hf _ hz, he⟩
    exact ih hf

end Nyll.NeukirchUchida.Positive
