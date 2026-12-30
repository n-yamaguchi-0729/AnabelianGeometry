/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LocalShape.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Three independent characters give a large quotient

By eliminating each preceding coordinate, find elements with triangular
images and a nonzero entry on each diagonal. This works for abstract groups
before imposing continuity on the three characters.
-/

public section

namespace Nyll.NeukirchUchida.LocalShape

variable {G C : Type*} [Group G] [CommGroup C] {p : ℕ} [Fact p.Prime]

private theorem second_character (hc : Nat.card C = p) (f g : G →* C)
    (hf : ∃ x, f x ≠ 1) (hg : ∀ i : ℕ, ∃ x, g x * f x ^ i ≠ 1) :
    ∃ y : f.ker, g y.val ≠ 1 := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨i, hi⟩ := mem_powers_of_prime_card hc (g' := (g x)⁻¹) hx
  obtain ⟨u, hu⟩ := hg i
  obtain ⟨j, hj⟩ := mem_powers_of_prime_card hc (g' := f u) hx
  change f x ^ j = f u at hj
  refine ⟨⟨u * (x ^ j)⁻¹, ?_⟩, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hj, mul_inv_cancel]
  · change g (u * (x ^ j)⁻¹) ≠ 1
    rw [map_mul, map_inv, map_pow, ← inv_pow, ← hi, pow_right_comm, hj]
    exact hu

private theorem third_character (hc : Nat.card C = p) (f g h : G →* C)
    (hf : ∃ x, f x ≠ 1) (hg : ∀ i : ℕ, ∃ x, g x * f x ^ i ≠ 1)
    (hh : ∀ i j : ℕ, ∃ x, h x * g x ^ i * f x ^ j ≠ 1) :
    ∃ z : G, f z = 1 ∧ g z = 1 ∧ h z ≠ 1 := by
  have h' (i : ℕ) : ∃ y : f.ker, h y.val * g y.val ^ i ≠ 1 :=
    second_character hc f (h * g ^ i) hf (hh i)
  obtain ⟨z, hz⟩ := second_character hc (g.domRestrict f.ker) (h.domRestrict f.ker)
    (second_character hc f g hf hg) h'
  exact ⟨z.val.val, z.val.property, z.property, hz⟩

variable [TopologicalSpace G]

/-- Three independent continuous characters with values in a group of order
`p` give the required continuous quotient. -/
theorem large_of_three [TopologicalSpace C] [DiscreteTopology C]
    (hc : Nat.card C = p) (f g h : G →ₜ* C)
    (hf : ∃ x, f x ≠ 1) (hg : ∀ i : ℕ, ∃ x, g x * f x ^ i ≠ 1)
    (hh : ∀ i j : ℕ, ∃ x, h x * g x ^ i * f x ^ j ≠ 1) : Large p G := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e : C ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hc
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card])
  let χ : Fin 3 → G →ₜ* C := ![f, g, h]
  let F : G →ₜ* (Fin 3 → Multiplicative (ZMod p)) :=
    { toFun := fun x i ↦ e (χ i x)
      map_one' := funext fun i ↦ by rw [map_one, map_one]; rfl
      map_mul' := fun x y ↦ funext fun i ↦ by rw [map_mul, map_mul]; rfl
      continuous_toFun := continuous_pi fun i ↦ continuous_of_discreteTopology.comp
        (χ i).continuous }
  refine ⟨F, fun a ↦ ?_⟩
  obtain ⟨z, hfz, hgz, hz⟩ := third_character hc f.toMonoidHom g.toMonoidHom
    h.toMonoidHom hf hg hh
  obtain ⟨y, hy⟩ := second_character hc f.toMonoidHom g.toMonoidHom hf hg
  obtain ⟨x, hx⟩ := hf
  have hfy : f y.val = 1 := y.property
  obtain ⟨i, hi⟩ := mem_powers_of_prime_card hc (g' := e.symm (a 0)) hx
  obtain ⟨j, hj⟩ := mem_powers_of_prime_card hc (g' := e.symm (a 1) / g (x ^ i)) hy
  obtain ⟨k, hk⟩ := mem_powers_of_prime_card hc
    (g' := e.symm (a 2) / h (x ^ i * y.val ^ j)) hz
  change f z = 1 at hfz
  change g z = 1 at hgz
  change g y.val ^ j = _ at hj
  change h z ^ k = _ at hk
  refine ⟨x ^ i * y.val ^ j * z ^ k, funext fun t ↦ ?_⟩
  apply e.eq_symm_apply.mp
  fin_cases t
  · change f _ = e.symm (a 0)
    simp only [map_mul, map_pow, hfz, hfy, one_pow, mul_one]
    exact hi
  · change g _ = e.symm (a 1)
    rw [map_mul, map_pow g z, hgz, one_pow, mul_one, map_mul, map_pow g y.val, hj,
      mul_div_cancel]
  · change h _ = e.symm (a 2)
    rw [map_mul, map_pow h z, hk, mul_div_cancel]

end Nyll.NeukirchUchida.LocalShape
