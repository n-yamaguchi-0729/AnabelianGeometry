/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Exponents
public import Nyll.NeukirchUchida.Cyclotomic.Torsion

/-! # Commutation on two successive radical extensions -/

@[expose] public section

namespace Nyll.NeukirchUchida.Cyclotomic

open Rigid

variable {K E A : Type*} [Field K] [Field E] [Field A] [Algebra K A]
    {i : E →+* A} {ζ : A} {σ τ : Gal(A/K)} {p : ℕ} [Fact p.Prime]
    {f g : E → ZMod p}

/-- Commutation on the radicals needed to compute the norm of `1 - u`. -/
def RadicalCommute (i : E →+* A) (σ τ : Gal(A/K)) (p : ℕ) : Prop :=
  ∀ (x : E) (v : A), (1 - v ^ p) ^ p = i x → σ (τ v) = τ (σ v)

omit [Fact p.Prime] in
theorem RadicalCommute.symm (h : RadicalCommute i σ τ p) : RadicalCommute i τ σ p :=
  fun x v e ↦ (h x v e).symm

omit [Fact p.Prime] in
theorem Fixes.pow_radical (ht : Fixes τ p) {u : A} (he : τ (u ^ p) = u ^ p) :
    (τ ^ p) u = u := by
  by_cases hu : u = 0
  · rw [hu, map_zero]
  have hr : (τ u / u) ^ p = 1 := by
    rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ hu)]
  rw [pow_apply_of_fixed_ratio (div_mul_cancel₀ (τ u) hu).symm (ht _ hr), hr, one_mul]

/-- Congruence modulo `p²` suffices, even though the radicals need not lie in a
Kummer extension of the original field. -/
theorem PowerCongruence.radicalCommute [Algebra.IsIntegral K A]
    (h : PowerCongruence σ τ 1 (p ^ 2)) (hs : ∀ x, σ (i x) = i x)
    (ht : ∀ x, τ (i x) = i x) (hf : Fixes τ p) : RadicalCommute i σ τ p := by
  intro x v hv
  have he : (1 - σ v ^ p) ^ p = i x := by
    rw [← map_pow, ← map_one σ, ← map_sub, ← map_pow, hv, hs]
  have h₁ := hf.pow_radical (u := 1 - σ v ^ p) (by rw [he, ht])
  rw [map_sub, map_one, sub_right_inj] at h₁
  have h₂ : (τ ^ (p ^ 2)) (σ v) = σ v := by
    rw [sq, pow_mul]
    exact (hf.pow p).pow_radical h₁
  obtain ⟨j, hj, e⟩ := h.exists_apply (σ v)
  change σ (τ (σ.symm (σ v))) = (τ ^ j) (σ v) at e
  rw [σ.symm_apply_apply] at e
  rw [e]
  have hpos : 1 < p ^ 2 := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)
  have hj' : j % (p ^ 2) = 1 := Eq.trans hj (Nat.mod_eq_of_lt hpos)
  conv_lhs => rw [← Nat.mod_add_div j (p ^ 2), hj', pow_add, pow_one, pow_mul,
    AlgEquiv.mul_apply]
  congr 1
  rw [AlgEquiv.coe_pow, Function.iterate_fixed h₂]

end Nyll.NeukirchUchida.Cyclotomic
