/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Cyclotomic
public import Mathlib.Algebra.CharP.Algebra

/-! # Artin–Schreier equations for the local centralizer -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsSepClosure K A]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (σ : A ≃+* A) (hσ : ∀ (g : Gal(A/K)) (u : A), σ (g u) = g (σ u))
    (τ : K ≃+* K) (he : ∀ x : K, σ (algebraMap K A x) = algebraMap K A (τ x))

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

include hσ he in
private theorem fixes_constants {m : ℕ} (hm : 0 < m)
    {c : A} (hc : c ^ (p ^ m) = c) : σ c = c := by
  by_cases h : c = 0
  · rw [h, map_zero]
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hn : 1 ≤ p ^ m := Nat.one_le_pow m _ hp.out.pos
  have : NeZero ((p ^ m - 1 : ℕ) : A) := by
    constructor
    rw [Nat.cast_sub hn, Nat.cast_pow, CharP.cast_eq_zero A p, zero_pow hm.ne',
      Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  apply fixes_roots σ hσ τ he (n := p ^ m - 1)
  apply mul_right_cancel₀ h
  rw [← pow_succ, Nat.sub_add_cancel hn, hc, one_mul]

include hσ he in
/-- In characteristic p the additive displacement of a base element belongs
to the image of every Artin–Schreier operator, including those with larger
constant fields. The witness descends to the original base. -/
theorem displacement_image (x : K) {m : ℕ} (hm : 0 < m) :
    ∃ w : K, w ^ (p ^ m) - w = τ x - x := by
  have : IsSepClosed A := IsSepClosure.sep_closed K
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨u, hu⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p (p ^ m)
    (1 : A) (-1) (-(algebraMap K A x)) (dvd_pow_self p hm.ne')
    (hp.out.two_le.trans (Nat.le_self_pow hm.ne' _)) (neg_ne_zero.mpr one_ne_zero)
  rw [one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_zero] at hu
  have hf (g : Gal(A/K)) : g (σ u - u) = σ u - u := by
    have hu' := congrArg g hu
    rw [map_sub, map_pow, g.commutes, ← hu] at hu'
    have hg : (g u - u) ^ (p ^ m) = g u - u := by
      rw [sub_pow_expChar_pow, sub_eq_sub_iff_sub_eq_sub]
      exact hu'
    have hfix := fixes_constants σ hσ τ he hm hg
    rw [map_sub, hσ] at hfix
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact hfix
  obtain ⟨w, hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  refine ⟨w, (algebraMap K A).injective ?_⟩
  rw [map_sub, map_pow, hw, sub_pow_expChar_pow, ← map_pow σ, map_sub, ← he, ← hu,
    map_sub σ]
  abel

end Nyll.NeukirchUchida.Local
