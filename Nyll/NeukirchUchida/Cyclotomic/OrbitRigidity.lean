/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Commuting
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-! # A rigidity criterion from a cyclotomic class

Restrict the two characters to the orbit of an element under multiplication
by a root of unity. The Steinberg identity gives a recurrence for consecutive
terms. Its period is a power of the characteristic of the coefficient field,
whereas the ratio in the recurrence lies in its multiplicative group.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Cyclotomic

open Rigid

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]

private theorem propagate (A : ℕ → ZMod p) {c d u : ZMod p}
    (hu : u ≠ 0) (hd : d ≠ 0) (ha : A 0 ≠ 0)
    (h : ∀ n, c * A (n + 1) * (u - A n) = d * A n * (u - A (n + 1))) (n : ℕ) :
    A n ≠ 0 ∧ c ^ n * A n * (u - A 0) = d ^ n * A 0 * (u - A n) := by
  induction n with
  | zero => exact ⟨ha, by simp only [pow_zero, one_mul]⟩
  | succ n ih =>
    refine ⟨fun he ↦ ?_, ?_⟩
    · have hh := h n
      rw [he, mul_zero, zero_mul, sub_zero] at hh
      exact mul_ne_zero (mul_ne_zero hd ih.1) hu hh.symm
    apply mul_left_cancel₀ ih.1
    rw [pow_succ, pow_succ]
    linear_combination c * A (n + 1) * ih.2 + d ^ n * A 0 * h n

private theorem periodic_aux (A : ℕ → ZMod p) {c d u : ZMod p} {r : ℕ}
    (hu : u ≠ 0) (hd : d ≠ 0) (hc : c ≠ d) (ha : A 0 ≠ 0)
    (hp : A (p ^ r) = A 0)
    (h : ∀ n, c * A (n + 1) * (u - A n) = d * A n * (u - A (n + 1))) :
    A 0 = u := by
  have he := (propagate A hu hd ha h (p ^ r)).2
  rw [hp, ZMod.pow_card_pow, ZMod.pow_card_pow, mul_assoc, mul_assoc] at he
  by_contra hn
  exact hc (mul_right_cancel₀ (mul_ne_zero ha (sub_ne_zero.mpr (Ne.symm hn))) he)

private theorem periodic (A : ℕ → ZMod p) {c d u : ZMod p} {r : ℕ}
    (hu : u ≠ 0) (hc : c ≠ d) (hp : A (p ^ r) = A 0)
    (h : ∀ n, c * A (n + 1) * (u - A n) = d * A n * (u - A (n + 1))) :
    A 0 = 0 ∨ A 0 = u := by
  by_cases hd : d = 0
  · by_cases ha : A 0 = u
    · exact Or.inr ha
    left
    have he := periodic_aux (fun n ↦ u - A n) hu (hc.trans_eq hd) (Ne.symm hc)
      (sub_ne_zero.mpr (Ne.symm ha)) (congrArg (u - ·) hp) (fun n ↦ by
        simp only [sub_sub_cancel]
        linear_combination -(h n))
    exact (sub_eq_self.mp he)
  exact or_iff_not_imp_left.mpr fun ha ↦ periodic_aux A hu hd hc ha hp h


/-- The Steinberg relation for two additive characters. -/
def Steinberg (f g : K → ZMod p) : Prop :=
  ∀ x, f x * g (1 - x) = g x * f (1 - x)

variable {f g : K → ZMod p} {w x : K}

private theorem collinear (hf : IsLog f) (hg : IsLog g) (h : Steinberg f g)
    (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (hn : x + y ≠ 0) :
    (f x - f y) * (g (x + y) - g y) = (g x - g y) * (f (x + y) - f y) := by
  have hh := h (-(x * y⁻¹))
  rw [show 1 - -(x * y⁻¹) = (x + y) * y⁻¹ by
    rw [add_mul, mul_inv_cancel₀ hy, sub_neg_eq_add, add_comm], hf.neg, hg.neg,
    hf.mul hx (inv_ne_zero hy), hg.mul hx (inv_ne_zero hy),
    hf.mul hn (inv_ne_zero hy), hg.mul hn (inv_ne_zero hy), hf.inv, hg.inv] at hh
  simpa only [sub_eq_add_neg] using hh

private theorem step (hf : IsLog f) (hg : IsLog g) (h : Steinberg f g)
    (hw : f w = 0) (hw' : f (1 - w) = 0) (hwg : g w ≠ 0) (hx : f x ≠ 0) :
    (g (1 - w) - g w) * f (1 - x * w) * (f x - f (1 - x)) =
      g (1 - w) * f (1 - x) * (f x - f (1 - x * w)) := by
  have hx' := hf.ne hx
  have hn : w ≠ 0 := hg.ne hwg
  have hn' : 1 - w ≠ 0 := sub_ne_zero.mpr (fun e ↦ hwg (e ▸ hg.one))
  have hxw : f (x * w) = f x := by rw [hf.mul hx' hn, hw, add_zero]
  have hs : 1 - x * w ≠ 0 :=
    sub_ne_zero.mpr fun e ↦ hx (hxw.symm.trans (e ▸ hf.one))
  have he : 1 - x + x * (1 - w) = 1 - x * w := by ring
  have h₁ := collinear hf hg h (1 - x) (x * (1 - w))
    (sub_ne_zero.mpr fun e ↦ hx (e ▸ hf.one)) (mul_ne_zero hx' hn') (he.trans_ne hs)
  rw [he, hf.mul hx' hn', hg.mul hx' hn', hw', add_zero] at h₁
  have h₂ := h (x * w)
  rw [hxw, hg.mul hx' hn] at h₂
  linear_combination f x * h₁ - (f (1 - x) - f x) * h₂ + (f (1 - x * w) - f x) * h x

/-- A cyclotomic class detected by just one of the two characters forces
the other to have rigid sums. -/
theorem Steinberg.rigid {r : ℕ} (h : Steinberg f g)
    (hf : IsLog f) (hg : IsLog g) (hp : w ^ (p ^ r) = 1)
    (hw : f w = 0) (hw' : f (1 - w) = 0) (hwg : g w ≠ 0) : RigidSum f := by
  apply hf.rigidSum
  intro x hx
  let A (n : ℕ) := f (1 - x * w ^ n)
  have h0 : A 0 = f (1 - x) := by simp only [A, pow_zero, mul_one]
  rw [← h0]
  refine periodic A hx (show g (1 - w) - g w ≠ g (1 - w) from
    fun he ↦ hwg (sub_eq_self.mp he)) (r := r) ?_ ?_
  · simp only [A, hp, pow_zero]
  intro n
  have hn : f (x * w ^ n) = f x := by
    induction n with
    | zero => rw [pow_zero, mul_one]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, hf.mul (hf.ne (ih.trans_ne hx)) (hg.ne hwg), ih, hw, add_zero]
  have t := step hf hg h hw hw' hwg (hn.trans_ne hx)
  rw [hn, mul_assoc (a := x), ← pow_succ] at t
  exact t

end Nyll.NeukirchUchida.Cyclotomic
