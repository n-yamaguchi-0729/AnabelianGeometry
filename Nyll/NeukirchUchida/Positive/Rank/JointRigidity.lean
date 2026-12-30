/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Criterion
public import Mathlib.Algebra.Field.ZMod

/-! # Joint rigidity for additive families of odd-order characters -/

public section

namespace Nyll.NeukirchUchida.Positive

open Rigid

variable {H : Type*} [Mul H] {ℓ : ℕ} [hp : Fact ℓ.Prime]
    {a b : H → ZMod ℓ}

/-- Odd characteristic lets us distinguish the first three terms of
any progression with nonzero common difference. -/
theorem two_ne_zero_of_odd (ho : Odd ℓ) : (2 : ZMod ℓ) ≠ 0 := by
  have hn : ℓ ≠ 2 := fun e ↦ (by decide : ¬Odd 2) (e ▸ ho)
  simpa only [Nat.cast_ofNat] using (show ((2 : ℕ) : ZMod ℓ) ≠ 0 by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ hn ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd))

private theorem two_fibers (ho : Odd ℓ)
    (ha : ∀ s t, a (s * t) = a s + a t) (hb : ∀ s t, b (s * t) = b s + b t)
    (h : ∀ s, a s = 0 ∨ b s = 0 ∨ a s = b s)
    {t : H} (ht : a t ≠ 0) (ht' : b t = 0) (s : H) : b s = 0 := by
  by_contra hs
  have h₁ : a s ≠ a (s * t) := by
    rw [ha]
    exact fun e ↦ ht (add_left_cancel (e.symm.trans (add_zero _).symm))
  have h₂ : a (s * t) ≠ a (s * t * t) := by
    rw [ha (s * t)]
    exact fun e ↦ ht (add_left_cancel (e.symm.trans (add_zero _).symm))
  have h₃ : a s ≠ a (s * t * t) := by
    rw [ha, ha, add_assoc, ← two_mul]
    exact fun e ↦ mul_ne_zero (two_ne_zero_of_odd ho) ht
      (add_left_cancel (e.symm.trans (add_zero _).symm))
  have d (u : H) (hu : b u = b s) : a u = 0 ∨ a u = b s := by
    have hv := h u
    rwa [hu, or_iff_right hs] at hv
  have e₀ := d s rfl
  have e₁ := d (s * t) (by rw [hb, ht', add_zero])
  have e₂ := d (s * t * t) (by rw [hb, hb, ht', add_zero, add_zero])
  rcases e₀ with h₀ | h₀ <;> rcases e₁ with h₁' | h₁' <;> rcases e₂ with h₂' | h₂' <;>
    first | exact h₁ (h₀.trans h₁'.symm) | exact h₂ (h₁'.trans h₂'.symm)
          | exact h₃ (h₀.trans h₂'.symm)

variable {F : Type*} [Field F]

/-- If a family is closed under pointwise addition, rigidity of each
coordinate implies rigidity of the entire family, with one common
choice of summand in every coordinate. -/
theorem rigidSum_family (ho : Odd ℓ) {f : F → H → ZMod ℓ}
    (hf : ∀ x s t, f x (s * t) = f x s + f x t)
    (hr : ∀ s, RigidSum (fun x ↦ f x s)) : RigidSum f := by
  intro x y hx hy hxy
  let a := fun s ↦ f (x + y) s - f x s
  let b := fun s ↦ f (x + y) s - f y s
  have ha (s t : H) : a (s * t) = a s + a t := by
    unfold a
    rw [hf, hf, add_sub_add_comm]
  have hb (s t : H) : b (s * t) = b s + b t := by
    unfold b
    rw [hf, hf, add_sub_add_comm]
  have h (s : H) : a s = 0 ∨ b s = 0 ∨ a s = b s := by
    by_cases e : f x s = f y s
    · exact Or.inr (Or.inr (by unfold a b; rw [e]))
    exact (hr s hx hy e).imp sub_eq_zero.mpr (fun he ↦ Or.inl (sub_eq_zero.mpr he))
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hxy
  have ht' : a t ≠ b t := fun e ↦ ht (sub_right_inj.mp e)
  rcases h t with e | e | e
  · left
    have h' (s : H) : b s = 0 ∨ a s = 0 ∨ b s = a s := by
      rcases h s with hs | hs | hs
      · exact Or.inr (Or.inl hs)
      · exact Or.inl hs
      exact Or.inr (Or.inr hs.symm)
    exact funext fun s ↦ sub_eq_zero.mp (two_fibers ho hb ha h'
      (fun he ↦ ht' (e.trans he.symm)) e s)
  · exact Or.inr (funext fun s ↦ sub_eq_zero.mp (two_fibers ho ha hb h
      (fun he ↦ ht' (he.trans e.symm)) e s))
  exact False.elim (ht' e)

end Nyll.NeukirchUchida.Positive
