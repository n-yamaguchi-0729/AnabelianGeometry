/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Nyll.NeukirchUchida.Order
public import Nyll.NeukirchUchida.Transcendental

/-!
# Algebraically closed finitely generated extensions
-/

public section

namespace Nyll.NeukirchUchida

/-- An algebraically closed field finitely generated over a subfield is algebraic
over it. Otherwise the norm of a root of a transcendental parameter would give
a fractional order of vanishing at zero. -/
theorem algebraic_of_closed_finiteType (k A : Type*) [Field k] [Field A] [Algebra k A]
    [Algebra.EssFiniteType k A] [IsAlgClosed A] : Algebra.IsAlgebraic k A := by
  refine ⟨fun x ↦ ?_⟩
  by_contra hx
  obtain ⟨K, alg, fin, hX⟩ := exists_ratFunc_algebra hx
  let d := Module.finrank (RatFunc K) A
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos d)
  have hn : Algebra.norm (RatFunc K) z ^ (d + 1) = RatFunc.X ^ d := by
    rw [← map_pow, hz, ← hX, Algebra.norm_algebraMap]
  have hd : d + 1 ∣ d := by
    apply dvd_of_eval_ne_zero (c := (0 : K)) (r := 1) (z := (Algebra.norm (RatFunc K) z)⁻¹)
    · rw [RatFunc.eval_one]
      exact one_ne_zero
    rw [map_zero, sub_zero, inv_pow, hn, inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero)]
  exact (Nat.not_succ_le_self d) (Nat.le_of_dvd Module.finrank_pos hd)

end Nyll.NeukirchUchida
