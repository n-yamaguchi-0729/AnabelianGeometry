/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.Analytic.FiniteOrderAutomorphism
public import Mathlib.Algebra.Module.Pi

/-!
# Translation on an integral lattice of functions

The odd-prime congruence argument in *Frobenius on coinvariants and cyclic
towers in metabelian geometry*, applied to an integral lattice on a finite
quotient. The lattice need not contain the characteristic functions themselves.
-/

public section

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- A translation acting trivially modulo the odd prime on a stable lattice
fixes the finite quotient. It suffices that the lattice separates zero from
the other points, as happens after clearing denominators in point indicators. -/
theorem translation_eq_zero_of_trivial_mod_prime
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {T : Type*} [AddCommGroup T] [Finite T]
    (L : Submodule ℤ_[p] (T → ℤ_[p]))
    (sep : ∀ t : T, t ≠ 0 → ∃ f : L, f.val t ≠ f.val 0)
    (t : T) (shift : L ≃ₗ[ℤ_[p]] L)
    (act : ∀ (f : L) (x : T), (shift f).val x = f.val (x + t))
    (trivial : ∀ f : L, ∃ g : L, shift f - f = (p : ℤ_[p]) • g) :
    t = 0 := by
  have separated (f : L)
      (h : ∀ n : ℕ, 0 < n → ∃ g : L, (p : ℤ_[p]) ^ n • g = f) : f = 0 := by
    apply Subtype.ext
    funext x
    change f.val x = 0
    by_contra hn
    obtain ⟨g, hg⟩ := h ((f.val x).valuation + 1) (Nat.succ_pos _)
    have he := congrArg (fun z : L => z.val x) hg
    change (p : ℤ_[p]) ^ ((f.val x).valuation + 1) * g.val x = f.val x at he
    have ng : g.val x ≠ 0 := fun hz => hn (he.symm.trans (by rw [hz, mul_zero]))
    have hv := PadicInt.valuation_p_pow_mul ((f.val x).valuation + 1) (g.val x) ng
    rw [he] at hv
    omega
  have iter (n : ℕ) (f : L) (x : T) :
      ((shift ^ n) f).val x = f.val (x + n • t) := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, zero_smul, add_zero]
      rfl
    | succ n ih =>
      rw [pow_succ']
      change (shift ((shift ^ n) f)).val x = _
      rw [act, ih, add_assoc, succ_nsmul, add_comm t]
  have fin : IsOfFinOrder shift := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨addOrderOf t, addOrderOf_pos t, ?_⟩
    apply LinearEquiv.ext
    intro f
    apply Subtype.ext
    funext x
    rw [iter, addOrderOf_nsmul_eq_zero, add_zero]
    rfl
  have idshift := AbFaithfulness.eq_one_of_isOfFinOrder_of_trivial_mod_prime
    hp separated shift fin trivial
  by_contra hn
  obtain ⟨f, hf⟩ := sep t hn
  have he := act f 0
  rw [idshift, zero_add] at he
  exact hf he.symm

end AnabelianGeometry.ArithmeticIsomorphisms
