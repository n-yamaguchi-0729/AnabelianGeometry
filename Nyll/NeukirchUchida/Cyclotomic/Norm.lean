/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Radical
public import Mathlib.FieldTheory.KummerExtension

/-! # The norm identity for a pair of radicals -/

public section

namespace Nyll.NeukirchUchida.Cyclotomic

open Rigid

variable {K E A : Type*} [Field K] [Field E] [Field A] [Algebra K A]
    {i : E →+* A} {ζ : A} {σ τ : Gal(A/K)} {p : ℕ} [Fact p.Prime]
    {f g : E → ZMod p}

theorem Exponents.base (h : Exponents i ζ τ f) [IsAlgClosed A] (x : E) : τ (i x) = i x := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (i x) (Fact.out : p.Prime).pos
  rw [← hu, map_pow, h.ratio x u hu, mul_pow, pow_right_comm, h.prim.pow_eq_one, one_pow, one_mul]

theorem RadicalCommute.orbit [IsAlgClosed A] (h : RadicalCommute i σ τ p)
    (hf : Exponents i ζ τ f) {x : E} {v : A} (he : (1 - v ^ p) ^ p = i x) (n : ℕ) :
    σ ((τ ^ n) v) = (τ ^ n) (σ v) := by
  induction n with
  | zero => simp only [pow_zero, AlgEquiv.one_apply]
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, h x, ih]
    rw [← map_pow, ← map_one (τ ^ n), ← map_sub, ← map_pow, he]
    rw [AlgEquiv.coe_pow, Function.iterate_fixed (hf.base x)]

open Polynomial in
theorem radical_prod {u v r : A} (hr : IsPrimitiveRoot r p) (ht : τ r = r)
    (hu : τ u = r * u) (hv : v ^ p = 1 - u) :
    (∏ n ∈ Finset.range p, (τ ^ n) v) ^ p = 1 - u ^ p := by
  have h := congrArg (eval 1) (X_pow_sub_C_eq_prod hr (Fact.out : p.Prime).pos
    (rfl : u ^ p = u ^ p))
  rw [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod] at h
  rw [← Finset.prod_pow, h]
  exact Finset.prod_congr rfl fun n _ ↦ by
    rw [← map_pow, hv, map_sub, map_one, pow_apply_of_fixed_ratio hu ht,
      eval_sub, eval_X, eval_C]


theorem RadicalCommute.compare_prod [IsAlgClosed A] (h : RadicalCommute i σ τ p)
    (hf : Exponents i ζ τ f) {x : E} {v : A} (he : (1 - v ^ p) ^ p = i x)
    (m : ℕ) (hm : σ (v ^ p) = (τ ^ m) (v ^ p)) :
    σ (∏ n ∈ Finset.range p, (τ ^ n) v) = (τ ^ m) (∏ n ∈ Finset.range p, (τ ^ n) v) := by
  by_cases hv : v = 0
  · simp only [hv, map_zero, Finset.prod_const, Finset.card_range,
      zero_pow (Fact.out : p.Prime).ne_zero]
  let a := σ v / (τ ^ m) v
  have hn := (map_ne_zero (τ ^ m)).mpr hv
  have ha : a ^ p = 1 := by
    unfold a
    rw [div_pow, ← map_pow, hm, map_pow, div_self (pow_ne_zero _ hn)]
  have hav : σ v = a * (τ ^ m) v := (div_mul_cancel₀ _ hn).symm
  rw [map_prod, map_prod]
  calc
    _ = ∏ n ∈ Finset.range p, a * (τ ^ m) ((τ ^ n) v) := Finset.prod_congr rfl fun n _ ↦ by
      rw [h.orbit hf he, hav, map_mul, hf.fix.pow n _ ha, ← AlgEquiv.mul_apply,
        ← AlgEquiv.mul_apply, ← pow_add, add_comm, pow_add]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ha, one_mul]

end Nyll.NeukirchUchida.Cyclotomic
