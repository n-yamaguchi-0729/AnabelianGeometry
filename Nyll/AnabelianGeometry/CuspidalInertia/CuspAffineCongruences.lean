module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.GroupTheory.PGroup

/-! # Prime-power orbit bounds for the affine cusp action -/

@[expose] public section

namespace AnabelianGeometry.CuspidalInertia

variable {A : Type*} [AddCommGroup A]

private theorem affineIterate_sub_eq_sum (f : A ≃ᵃ[ℤ] A) (x : A) (n : ℕ) :
    (f ^ n) x - x = ∑ i ∈ Finset.range n, (f.linear ^ i) (f x - x) := by
  induction n with
  | zero => simp only [pow_zero, AffineEquiv.coe_one, id_eq, sub_self, Finset.range_zero, map_sub,
      Finset.sum_sub_distrib, Finset.sum_empty]
  | succ n ih =>
    have hlin : (f ^ n).linear = f.linear ^ n := map_pow AffineEquiv.linearHom f n
    have hmove : (f ^ n) (f x) - (f ^ n) x = (f.linear ^ n) (f x - x) := by
      rw [← hlin]
      exact ((f ^ n).toAffineMap.linear_apply_vsub (f x) x).symm
    rw [Finset.sum_range_succ, ← ih, ← hmove, pow_succ]
    change (f ^ n) (f x) - x = ((f ^ n) x - x) + ((f ^ n) (f x) - (f ^ n) x)
    abel

/-- Applying the affine automorphism `p` times improves its congruence
with the identity by one level. -/
private theorem affine_pow_sub_exists_nsmul_succ (f : A ≃ᵃ[ℤ] A) (p r : ℕ)
    (hf : ∀ x : A, ∃ y : A, f x - x = (p ^ (r + 1)) • y) (x : A) :
    ∃ y : A, (f ^ p) x - x = (p ^ (r + 2)) • y := by
  classical
  have hbase (x : A) : ∃ y : A, f x - x = p • y := by
    obtain ⟨y, hy⟩ := hf x
    exact ⟨p ^ r • y, by rw [hy, pow_succ p r, mul_nsmul]⟩
  have hlinear (v : A) : ∃ y : A, f.linear v - v = p • y := by
    obtain ⟨a, ha⟩ := hbase v
    obtain ⟨b, hb⟩ := hbase 0
    have hv : f.linear v = f v - f 0 := by
      change f.toAffineMap.linear v = f.toAffineMap v - f.toAffineMap 0
      simpa only [vsub_eq_sub, sub_zero] using f.toAffineMap.linear_apply_vsub v 0
    refine ⟨a - b, ?_⟩
    rw [nsmul_sub, ← ha, ← hb, hv]
    abel
  have hlinpow (i : ℕ) (v : A) : ∃ t : A, (f.linear ^ i) v - v = p • t := by
    induction i with
    | zero => exact ⟨0, by simp only [pow_zero, one_apply_eq_self, sub_self, nsmul_zero]⟩
    | succ i ih =>
      obtain ⟨a, ha⟩ := hlinear v
      obtain ⟨b, hb⟩ := ih
      let e := f.linear ^ i
      refine ⟨e a + b, ?_⟩
      have he : e (f.linear v) - e v = p • e a := by
        rw [← map_sub, ha, map_nsmul]
      rw [pow_succ]
      change e (f.linear v) - v = p • (e a + b)
      rw [nsmul_add, ← he, ← hb]
      abel
  obtain ⟨y, hy⟩ := hf x
  choose w hw using fun i => hlinpow i y
  have hsum : (∑ i ∈ Finset.range p, (f.linear ^ i) y) =
      p • (y + ∑ i ∈ Finset.range p, w i) := by
    have hterm (i : ℕ) : (f.linear ^ i) y = y + p • w i := by
      rw [← hw i]
      abel
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      Finset.smul_sum, nsmul_add]
  refine ⟨y + ∑ i ∈ Finset.range p, w i, ?_⟩
  rw [affineIterate_sub_eq_sum]
  calc
    _ = p ^ (r + 1) • ∑ i ∈ Finset.range p, (f.linear ^ i) y := by
      simp only [hy, map_nsmul, Finset.smul_sum]
    _ = _ := by rw [hsum, ← mul_nsmul, ← pow_succ' p (r + 1)]

/-- An affine action trivial modulo `p` has a `p`-power period at every
stage of the prime-power quotient tower. -/
theorem affine_primePower_iterate_sub_exists_nsmul (f : A ≃ᵃ[ℤ] A) (p : ℕ)
    (hf : ∀ x : A, ∃ y : A, f x - x = p • y) (n : ℕ) (x : A) :
    ∃ y : A, (f ^ (p ^ n)) x - x = (p ^ (n + 1)) • y := by
  induction n generalizing x with
  | zero => simpa using hf x
  | succ n ih =>
    rw [pow_succ p n, pow_mul]
    exact affine_pow_sub_exists_nsmul_succ (f ^ (p ^ n)) p n ih x

/-- If a cyclic action has a prime-power period on a finite stage, every
orbit there has prime-power cardinality. -/
theorem card_cuspOrbit_of_generator_primePower_period
    {P T : Type*} [Group P] [Finite T] [MulAction P T] {p : ℕ} [Fact p.Prime]
    (g : P) (hg : Subgroup.zpowers g = ⊤) (m : ℕ) (h : ∀ t : T, g ^ (p ^ m) • t = t)
    (t : T) : ∃ n : ℕ, Nat.card (MulAction.orbit P t) = p ^ n := by
  let e := MulAction.toPermHom P T
  let R := e.range
  let : MulAction R T := MulAction.compHom T R.subtype
  have he : e g ^ (p ^ m) = 1 := by
    apply Equiv.ext
    intro x
    rw [← map_pow]
    exact h x
  have hR : IsPGroup p R := isPGroup_iff_pow_pow_eq_one.mpr (by
    rintro ⟨_, v, rfl⟩
    have hv : v ∈ Subgroup.zpowers g := hg.symm ▸ Subgroup.mem_top v
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
    obtain ⟨n, hn⟩ := orderOf_dvd_of_pow_eq_one he
    refine ⟨m, Subtype.ext ?_⟩
    change (e (g ^ a)) ^ (p ^ m) = 1
    rw [map_zpow, hn, pow_mul, zpow_pow_orderOf, one_pow])
  have hEq : MulAction.orbit P t = MulAction.orbit R t := by
    ext x
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨e.rangeRestrict v, hv⟩
    · rintro ⟨r, hr⟩
      obtain ⟨v, rfl⟩ := e.rangeRestrict_surjective r
      exact ⟨v, hr⟩
  rw [hEq]
  exact hR.card_orbit t

end AnabelianGeometry.CuspidalInertia
