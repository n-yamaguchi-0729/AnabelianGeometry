/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Conjugation
public import Nyll.NeukirchUchida.Cyclotomic.OrbitRigidity

/-! # Reading a Kummer character in prime-order coordinates -/

@[expose] public section

namespace Nyll.NeukirchUchida.Cyclotomic

open Rigid

variable {K E A : Type*} [Field K] [Field E] [Field A] [Algebra K A]
    {i : E →+* A} {ζ : A} {σ τ : Gal(A/K)} {p : ℕ} [Fact p.Prime]
    {f g : E → ZMod p}

/-- Exponents of the action on radicals for an embedded fixed field. -/
structure Exponents (i : E →+* A) (ζ : A) (τ : Gal(A/K)) (f : E → ZMod p) : Prop where
  /-- The reference root generates all possible ratios. -/
  prim : IsPrimitiveRoot ζ p
  /-- The ratios are independent of the lift. -/
  fix : Fixes τ p
  /-- The value on zero is fixed by convention. -/
  zero : f 0 = 0
  /-- The exponent on any radical. -/
  ratio : ∀ x u, u ^ p = i x → τ u = ζ ^ (f x).val * u

theorem exists_exponents [IsAlgClosed A] (i : E →+* A) (hζ : IsPrimitiveRoot ζ p)
    (ht : Fixes τ p) (h : ∀ x, τ (i x) = i x) :
    ∃ f : E → ZMod p, Exponents i ζ τ f := by
  have hp : p.Prime := Fact.out
  have aux (x : E) : ∃ a : ZMod p, (x = 0 → a = 0) ∧ ∀ u, u ^ p = i x →
      τ u = ζ ^ a.val * u := by
    by_cases hx : x = 0
    · subst x
      refine ⟨0, fun _ ↦ rfl, fun u hu ↦ ?_⟩
      rw [map_zero] at hu
      rw [eq_zero_of_pow_eq_zero hu, map_zero, mul_zero]
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (i x) hp.pos
    have hn : u ^ p ≠ 0 := hu.trans_ne (map_ne_zero i |>.mpr hx)
    have h₁ : (τ u / u) ^ p = 1 := by
      rw [div_pow, ← map_pow, hu, h, div_self ((map_ne_zero i).mpr hx)]
    obtain ⟨n, hn', he⟩ := hζ.eq_pow_of_pow_eq_one h₁
    refine ⟨n, fun h0 ↦ (hx h0).elim, fun v hv ↦ ?_⟩
    have hu' : u ≠ 0 := fun he' ↦ hn (by rw [he', zero_pow hp.ne_zero])
    have h₂ : (v / u) ^ p = 1 := by rw [div_pow, hv, hu, div_self ((map_ne_zero i).mpr hx)]
    have h₃ := ht _ h₂
    rw [map_div₀] at h₃
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn', he, div_mul_eq_mul_div]
    rw [eq_div_iff hu', mul_comm (τ u)]
    exact (div_eq_div_iff ((map_ne_zero τ).mpr hu') hu').mp h₃
  choose f h0 hr using aux
  exact ⟨f, hζ, ht, h0 0 rfl, hr⟩

namespace Exponents

theorem eq_cast (h : Exponents i ζ τ f) {x : E} {u : A} {a : ℕ}
    (hx : x ≠ 0) (hu : u ^ p = i x) (ha : τ u = ζ ^ a * u) : f x = a := by
  have hn : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (Fact.out : p.Prime).ne_zero] at hu
    exact hx (i.injective (hu.symm.trans (map_zero i).symm))
  have he := mul_right_cancel₀ hn ((h.ratio x u hu).symm.trans ha)
  have hm := (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p, (Fact.out : p.Prime).pos, h.prim.pow_eq_one⟩).pow_eq_pow_iff_modEq.mp he
  rw [← h.prim.eq_orderOf, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at hm
  exact hm

theorem zero_iff (h : Exponents i ζ τ f) {x : E} {u : A} (hu : u ^ p = i x) :
    f x = 0 ↔ τ u = u := by
  refine ⟨fun he ↦ by rw [h.ratio x u hu, he, ZMod.val_zero, pow_zero, one_mul], fun he ↦ ?_⟩
  by_cases hx : x = 0
  · exact hx ▸ h.zero
  simpa only [Nat.cast_zero] using h.eq_cast (a := 0) hx hu (by rw [he, pow_zero, one_mul])

theorem log [IsAlgClosed A] (h : Exponents i ζ τ f) (ho : Odd p) : IsLog f := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨h.zero, fun x ↦ ?_, fun {x y} hx hy ↦ ?_⟩
  · by_cases hx : x = 0
    · rw [hx, neg_zero]
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (i x) hp
    rw [← ZMod.natCast_zmod_val (f x)]
    apply h.eq_cast (neg_ne_zero.mpr hx) (u := -u) (by rw [ho.neg_pow, hu, map_neg])
    rw [map_neg, h.ratio _ _ hu, mul_neg]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (i x) hp
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (i y) hp
  have he := h.eq_cast (a := (f x).val + (f y).val) (mul_ne_zero hx hy) (u := u * v)
    (by rw [mul_pow, hu, hv, map_mul]) (by
      rw [map_mul, h.ratio x u hu, h.ratio y v hv, pow_add]
      ac_rfl)
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using he

end Exponents

end Nyll.NeukirchUchida.Cyclotomic
