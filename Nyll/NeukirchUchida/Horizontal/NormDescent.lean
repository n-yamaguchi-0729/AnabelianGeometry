/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Norm.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Effective descent of power classes along finite extensions

If coherent power classes become representable in a finite extension, they
were representable over the original field. Taking norms restricts the
possible representatives to a single finite set of roots.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Module Polynomial

variable {C E : Type*} [Field C] [Field E] [Algebra C E] [FiniteDimensional C E]

/-- For compatible tests invariant under multiplication by powers, a
representative after finite base change yields a common representative. -/
theorem descend_powers (r : ℕ → Cˣ → Prop)
    (hcut : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → m ∣ n → ∀ c, r n c → r m c)
    (hmul : ∀ n : ℕ, n ≠ 0 → ∀ c u : Cˣ, r n c → r n (u ^ n * c))
    {w : E} (hw : w ≠ 0)
    (h : ∀ n : ℕ, n ≠ 0 → ∃ c : Cˣ, r n c ∧ ∃ z : E, z ^ n = w / algebraMap C E c) :
    ∃ c : Cˣ, ∀ n : ℕ, n ≠ 0 → r n c := by
  classical
  let d := finrank C E
  have hd : 0 < d := finrank_pos
  let roots := nthRootsFinset d (Algebra.norm C w)
  have hs := roots.finite_toSet.preimage (Units.val_injective (α := C)).injOn
  by_contra! bad
  choose n hn hn' using bad
  let m := (hs.toFinset.sup n).factorial
  have hm : m ≠ 0 := (Nat.factorial_pos _).ne'
  have hmd := mul_ne_zero hm hd.ne'
  obtain ⟨c, hc, z, hz⟩ := h _ hmd
  have hc₀ := (_root_.map_ne_zero (algebraMap C E)).mpr c.ne_zero
  have hz₀ : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hmd] at hz
    exact div_ne_zero hw hc₀ hz.symm
  let u := Units.mk0 (Algebra.norm C z) (Algebra.norm_ne_zero_iff.mpr hz₀)
  have hr := hmul m hm c u (hcut _ _ hm hmd (dvd_mul_right m d) c hc)
  have hu : u ^ m * c ∈ hs.toFinset := by
    apply hs.mem_toFinset.mpr
    apply (mem_nthRootsFinset hd _).mpr
    rw [Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
    change Algebra.norm C z ^ (m * d) * (c : C) ^ finrank C E = _
    rw [← map_pow, hz, ← Algebra.norm_algebraMap, ← map_mul, div_mul_cancel₀ _ hc₀]
  have hdiv : n (u ^ m * c) ∣ m :=
    Nat.dvd_factorial (Nat.pos_of_ne_zero (hn _)) (Finset.le_sup (f := n) hu)
  exact hn' _ (hcut _ _ (hn _) hm hdiv _ hr)

end Nyll.NeukirchUchida.Horizontal
