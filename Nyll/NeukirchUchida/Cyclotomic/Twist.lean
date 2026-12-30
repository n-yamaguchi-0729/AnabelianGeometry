/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.GroupTest

/-! # Removing the finite-order exception in a cyclotomic comparison -/

public section

namespace Nyll.NeukirchUchida.Cyclotomic

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {σ τ : Gal(A/K)} {p : ℕ}

theorem mul_pow_on_root {n : ℕ} [NeZero n] (σ τ : Gal(A/K)) {z : A} (hz : z ^ n = 1)
    (m : ℕ) : ((σ * τ) ^ m) z = (σ ^ m) ((τ ^ m) z) := by
  induction m with
  | zero => simp only [pow_zero, AlgEquiv.one_apply]
  | succ m ih =>
    rw [pow_succ', pow_succ' σ, pow_succ' τ, AlgEquiv.mul_apply, ih, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply, AlgEquiv.mul_apply, commute_on_root τ (σ ^ m)
        (show (τ ^ m) z ^ n = 1 by rw [← map_pow, hz, map_one])]

/-- An element fixing the bottom layer can always be tested after multiplication
by a pro-p element acting nontrivially on the tower. -/
theorem remove_torsion [Algebra.IsIntegral K A] [Algebra.IsIntegral L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (hp : p.Prime) {D : Subgroup Gal(A/K)}
    (ht : τ ∈ D) (htp : IsPElement p τ) (hn : ∃ n, ¬ Fixes τ (p ^ n))
    (h : ∀ g ∈ D, Fixes (φ g) p → (∃ n, ¬ Fixes (g ^ (p - 1)) (p ^ n)) → Fixes g p)
    (hs : σ ∈ D) (he : Fixes (φ σ) p) : Fixes σ p := by
  by_cases hex : ∃ n, ¬ Fixes (σ ^ (p - 1)) (p ^ n)
  · exact h σ hs he hex
  push Not at hex
  obtain ⟨n, hn⟩ := hn
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he' : Fixes (φ (τ * σ)) p := by
    rw [map_mul]
    intro z hz
    rw [AlgEquiv.mul_apply, he _ hz, (htp.map φ).fixes_prime hp _ hz]
  have hne : ¬ Fixes ((τ * σ) ^ (p - 1)) (p ^ n) := by
    intro hfix
    apply hn
    apply mem_rootStabilizer.mp
    refine htp.mem_of_pow (i := p - 1)
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by have := hp.one_lt; omega)
        (by have := hp.one_lt; omega))).symm (mem_rootStabilizer.mpr ?_)
    intro z hz
    simpa only [mul_pow_on_root τ σ hz, hex n z hz] using hfix z hz
  intro z hz
  apply τ.injective
  exact (h _ (D.mul_mem ht hs) he' ⟨n, hne⟩ z hz).trans (htp.fixes_prime hp _ hz).symm

end Nyll.NeukirchUchida.Cyclotomic
