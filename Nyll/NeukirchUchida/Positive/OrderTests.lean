/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.PowerSeparation
public import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Int.Basic

/-! # Testing multiplicative relations by integral orders -/

public section

open WithZero

namespace Nyll.NeukirchUchida.Positive

variable {k T : Type*} [Field k] [Field T] [Algebra k T] [Algebra.EssFiniteType k T]

/-- Vanishing of all orders detects algebraic units over a finite-type base. -/
theorem algebraic_of_orders {x : Tˣ}
    (h : ∀ f : Additive Tˣ →ₗ[ℤ] ℤ, f (Additive.ofMul x) = 0) :
    IsAlgebraic k (x : T) := by
  by_contra ht
  obtain ⟨v, hv⟩ := exists_order ht
  let f : Additive Tˣ →+ ℤ :=
    { toFun := fun z ↦ log (v (z.toMul : T))
      map_zero' := by change log (v 1) = 0; rw [map_one, log_one]
      map_add' := fun a b ↦ by
        change log (v ((a.toMul : T) * (b.toMul : T))) = _
        rw [map_mul, log_mul (a.toMul.isUnit.map v).ne_zero (b.toMul.isUnit.map v).ne_zero] }
  exact hv (h f.toIntLinearMap)

variable {p n : ℕ} {G : Type*} [CommGroup G]

/-- A radical extracted after any finite Frobenius power is invisible
modulo a prime-to-characteristic order. -/
theorem dvd_order_of_power (hn : p.Coprime n) {x : G}
    (h : ∃ (s : ℕ) (z : G), x ^ p ^ s = z ^ n) (f : Additive G →ₗ[ℤ] ℤ) :
    (n : ℤ) ∣ f (Additive.ofMul x) := by
  obtain ⟨s, z, hz⟩ := h
  have he := congrArg (fun a ↦ f (Additive.ofMul a)) hz
  simp only [ofMul_pow, map_nsmul, nsmul_eq_mul] at he
  rw [← (hn.pow_left s).symm.isCoprime.dvd_mul_left_iff]
  exact ⟨_, he⟩

end Nyll.NeukirchUchida.Positive
