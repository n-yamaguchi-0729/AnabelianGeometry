/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

/-! # Odd order roots generate the algebraic closure of a finite field -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {S : Type*} [Field S] {p : ℕ} [hp : Fact p.Prime] [CharP S p]

omit [Fact p.Prime] [CharP S p] in
private theorem fixed_odd (σ : S ≃+* S)
    (h : ∀ ℓ : ℕ, ℓ.Prime → Odd ℓ → ℓ ≠ p → ∀ (n : ℕ) (z : S), z ^ ℓ ^ n = 1 → σ z = z)
    {m : ℕ} (hm : Odd m) (hpm : ¬ p ∣ m) {z : S} (hz : z ^ m = 1) : σ z = z := by
  obtain ⟨k, hk⟩ := hm
  have hm' : m ≠ 0 := by omega
  have hz' : z ≠ 0 := fun e ↦ zero_ne_one ((zero_pow hm').symm.trans (e ▸ hz))
  have hd : orderOf (σ z / z) ∣ m := orderOf_dvd_of_pow_eq_one (by
    rw [div_pow, ← map_pow, hz, map_one, div_one])
  apply (div_eq_one_iff_eq hz').mp
  apply orderOf_eq_one_iff.mp
  by_contra e
  obtain ⟨ℓ, hℓ, hd'⟩ := Nat.exists_prime_and_dvd e
  have hd'' := hd'.trans hd
  have ho := hℓ.odd_of_ne_two (by rintro rfl; omega)
  have hne : ℓ ≠ p := fun e ↦ hpm (e ▸ hd'')
  obtain ⟨r, a, ha, hma⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm' ℓ hℓ.ne_one
  have he := h ℓ hℓ ho hne r (z ^ a) (by rw [← pow_mul, Nat.mul_comm, ← hma, hz])
  exact ha (hd'.trans (orderOf_dvd_of_pow_eq_one (by
    rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ hz')])))

omit [CharP S p] in
private theorem auxiliary_order {q : ℕ} (hq : p ∣ q) :
    Odd (q ^ 2 + q + 1) ∧ ¬ p ∣ q ^ 2 + q + 1 := by
  constructor
  · rw [sq, ← Nat.mul_succ]
    exact (Nat.even_mul_succ_self q).add_one
  have hd : p ∣ q ^ 2 + q := dvd_add (dvd_pow hq (by decide : 2 ≠ 0)) hq
  exact fun h ↦ hp.out.not_dvd_one ((Nat.dvd_add_right hd).mp h)

private theorem ratio_root {q m : ℕ} (hq : 1 < q) (hm : m = q ^ 2 + q + 1)
    {x y : S} (hx : x ^ q = x) (hy : y ^ m = 1) (ha : y ^ q ≠ y)
    (hf : ∀ a b : S, (a + b) ^ q = a ^ q + b ^ q) :
    ∃ w : S, w ^ m = 1 ∧ w ≠ 1 ∧ x + y ^ q = w * (x + y) := by
  let z := x + y
  have hz : z ^ q = x + y ^ q := (hf _ _).trans (by rw [hx])
  have hz' : z ^ q ≠ z := fun e ↦ ha (add_left_cancel (hz.symm.trans e))
  have hz₀ : z ≠ 0 := fun e ↦ hz' (by rw [e, zero_pow (by omega : q ≠ 0)])
  have hpow : (z ^ q) ^ q = x + (y ^ q) ^ q := by rw [hz, hf, hx]
  have he : (q - 1) * m + 1 = q * q * q := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    rw [hm, ht, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have hy' : ((y ^ q) ^ q) ^ q = y := by
    rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc, ← he, pow_succ, Nat.mul_comm, pow_mul,
      hy, one_pow, one_mul]
  refine ⟨z ^ q / z, ?_, mt (div_eq_one_iff_eq hz₀).mp hz', hz.symm.trans
    (div_mul_cancel₀ _ hz₀).symm⟩
  rw [show z ^ q / z = z ^ (q - 1) by
    rw [div_eq_iff hz₀, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]]
  apply mul_right_cancel₀ hz₀
  rw [← pow_mul, ← pow_succ, he, pow_mul, pow_mul, hpow, hf, hx, hy', one_mul]

private theorem fixed_periodic [IsAlgClosed S] (σ : S ≃+* S)
    (h : ∀ ℓ : ℕ, ℓ.Prime → Odd ℓ → ℓ ≠ p → ∀ (n : ℕ) (z : S), z ^ ℓ ^ n = 1 → σ z = z)
    {r : ℕ} (hr : r ≠ 0) {x : S} (hx : x ^ p ^ r = x) : σ x = x := by
  let q := p ^ r
  let m := q ^ 2 + q + 1
  have hq : 1 < q := one_lt_pow₀ hp.out.one_lt hr
  obtain ⟨ho, hd⟩ := auxiliary_order (p := p) (q := q) (dvd_pow_self _ hr)
  have : NeZero m := ⟨by unfold m; omega⟩
  have : NeZero (m : S) := ⟨mt (CharP.cast_eq_zero_iff S p m).mp hd⟩
  obtain ⟨y, hy⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot S m
  have ha : y ^ q ≠ y := by
    intro e
    exact hq.ne' (hy.pow_inj (by unfold m; omega : q < m) (by unfold m; omega : 1 < m)
      (e.trans (pow_one _).symm))
  obtain ⟨w, hw, hw', he⟩ := ratio_root hq (rfl : m = q ^ 2 + q + 1)
    hx hy.pow_eq_one ha (fun a b ↦ add_pow_char_pow a b p r)
  have hm := congrArg σ he
  rw [map_add, map_pow, map_mul, map_add, fixed_odd σ h ho hd hy.pow_eq_one,
    fixed_odd σ h ho hd hw] at hm
  have hb := congrArg₂ (· - ·) hm he
  rw [add_sub_add_right_eq_sub, ← mul_sub, add_sub_add_right_eq_sub] at hb
  by_contra ht
  exact hw' ((mul_eq_right₀ (sub_ne_zero.mpr ht)).mp hb.symm)

open IntermediateField in
/-- Odd primary roots away from the characteristic suffice, even in
odd characteristic. Use the norm-one group of a cubic extension to
write a given finite-field element as a quotient of differences. -/
theorem fixed_by_odd_roots [IsAlgClosed S] (R : Type*) [Field R] [Finite R]
    [Algebra R S] [Algebra.IsAlgebraic R S] (σ : S ≃+* S)
    (h : ∀ ℓ : ℕ, ℓ.Prime → Odd ℓ → ℓ ≠ p → ∀ (n : ℕ) (z : S), z ^ ℓ ^ n = 1 → σ z = z) :
    σ = 1 := by
  apply RingEquiv.ext
  intro x
  let F := R⟮x⟯
  have : FiniteDimensional R F := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Finite F := Module.finite_of_finite R
  let := Fintype.ofFinite F
  have : CharP F p := (algebraMap F S).charP (algebraMap F S).injective p
  obtain ⟨r, -, he⟩ := FiniteField.card F p
  apply fixed_periodic σ h r.pos.ne'
  rw [← he]
  exact congrArg Subtype.val (FiniteField.pow_card (⟨x, mem_adjoin_simple_self R x⟩ : F))

end Nyll.NeukirchUchida.Positive
