/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.GroupWithZero.Action.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # The order of a Frobenius displacement on a prime-to-p orbit -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
  {p n : ℕ}

private theorem nsmul_displacement (g : G) (y : A) (m : ℕ)
    (h : g • (m • (g • y - y)) = m • (g • y - y)) (n : ℕ) :
    (n * m) • (g • y - y) = m • (g ^ n • y - y) := by
  induction n with
  | zero => rw [Nat.zero_mul, zero_smul, pow_zero, one_smul, sub_self, smul_zero]
  | succ n ih =>
    have hg := congrArg (fun z => g • z) ih
    have hcomm (a : A) (k : ℕ) : g • (k • a) = k • (g • a) :=
      map_nsmul (DistribMulAction.toAddEquiv A g) k a
    change g • ((n * m) • (g • y - y)) = g • (m • (g ^ n • y - y)) at hg
    rw [mul_smul n m, hcomm _ n, h, hcomm _ m, smul_sub g,
      ← mul_smul g (g ^ n) y, ← pow_succ'] at hg
    rw [Nat.succ_mul, add_smul, mul_smul, hg, ← smul_add, sub_add_sub_cancel]

/-- If the action fixes p-torsion, the difference of two successive
points of an orbit of length prime to p also has order prime to p. -/
theorem coprime_addOrderOf_displacement (hp : p.Prime) (g : G)
    (ht : ∀ z : A, p • z = 0 → g • z = z) (y : A)
    (hn : p.Coprime n) (hy : g ^ n • y = y)
    (hd : 0 < addOrderOf (g • y - y)) :
    p.Coprime (addOrderOf (g • y - y)) := by
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨m, hm⟩
  have hm' : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [hm, he, Nat.mul_zero] at hd
    exact lt_irrefl _ hd
  have hz : p • (m • (g • y - y)) = 0 := by
    rw [← mul_smul, ← hm, addOrderOf_nsmul_eq_zero]
  have he := nsmul_displacement g y m (ht _ hz) n
  rw [hy, sub_self, smul_zero] at he
  have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
  rw [hm] at hdiv
  exact hp.coprime_iff_not_dvd.mp hn (Nat.dvd_of_mul_dvd_mul_right hm' hdiv)

/-- On a point of finite order prime to p, some positive multiple of p
acts as the identity. -/
theorem exists_multiplier_of_coprime_order (hp : p.Prime) (x : A)
    (hd : 0 < addOrderOf x) (hc : p.Coprime (addOrderOf x)) :
    ∃ m : ℕ, m ≠ 0 ∧ p ∣ m ∧ m • x = x := by
  let m := p ^ Nat.totient (addOrderOf x)
  refine ⟨m, pow_ne_zero _ hp.ne_zero, dvd_pow_self _ (Nat.totient_pos.mpr hd).ne', ?_⟩
  have he : m % addOrderOf x = 1 % addOrderOf x := Nat.ModEq.pow_totient hc
  rw [← mod_addOrderOf_nsmul x m, he, mod_addOrderOf_nsmul, one_smul]

end AlgebraicCurve.Divisor.ThetaCycle
