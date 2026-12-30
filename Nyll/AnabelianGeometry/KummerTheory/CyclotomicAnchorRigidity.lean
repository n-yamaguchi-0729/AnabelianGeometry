/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.Concrete.Cyclotomic.RationalCyclotomicField
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Algebraic rigidity of three cyclotomic anchors

The exact prime-to-order Kummer kernel makes it possible to replace complex
distances by the action of one rational cyclotomic automorphism.
-/

@[expose] public section

open _root_.KummerTheory

namespace AnabelianGeometry.KummerTheory

private theorem pow_eq_pow_mod_of_pow_eq_one {M : Type*} [Monoid M]
    (x : M) {N : ℕ} (hx : x ^ N = 1) (r : ℕ) :
    x ^ r = x ^ (r % N) := by
  calc
    x ^ r = x ^ (r % N + N * (r / N)) :=
      congrArg (fun i : ℕ => x ^ i) (Nat.mod_add_div r N).symm
    _ = x ^ (r % N) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]

private theorem exists_fixing_roots_inverting_anchor
    {N m : ℕ} (hN : N ≠ 0) (hm : m ≠ 0) (hcop : N.Coprime m)
    (z : SeparableClosure ℚ) (hz : z ^ m = 1) :
    ∃ σ : SeparableClosure ℚ ≃ₐ[ℚ] SeparableClosure ℚ,
      (∀ η : SeparableClosure ℚ, η ^ N = 1 → σ η = η) ∧ σ z = z⁻¹ := by
  let _ : NeZero (N * m) := ⟨mul_ne_zero hN hm⟩
  let crt := ZMod.chineseRemainder hcop
  have hSquare : ((1, -1) : ZMod N × ZMod m) * (1, -1) = 1 :=
    Prod.ext (one_mul 1) ((neg_mul_neg (1 : ZMod m) 1).trans (one_mul 1))
  let v : (ZMod N × ZMod m)ˣ :=
    { val := (1, -1)
      inv := (1, -1)
      val_inv := hSquare
      inv_val := hSquare }
  let u : (ZMod (N * m))ˣ := Units.map crt.symm.toMonoidHom v
  let r := u.val.val
  have hr : ((r : ZMod N), (r : ZMod m)) = (1, -1) := by
    calc
      ((r : ZMod N), (r : ZMod m)) = crt (r : ZMod (N * m)) :=
        (map_natCast crt r).symm
      _ = crt u.val := congrArg crt (ZMod.natCast_zmod_val u.val)
      _ = (1, -1) := by
        change crt (crt.symm (1, -1)) = (1, -1)
        exact crt.apply_symm_apply _
  have hrN : r % N = 1 % N := (ZMod.natCast_eq_natCast_iff' r 1 N).mp
    (by simpa only [Nat.cast_one] using congrArg Prod.fst hr)
  have hrm : (r : ZMod m) = -1 := congrArg Prod.snd hr
  have hd : m ∣ r + 1 := (ZMod.natCast_eq_zero_iff (r + 1) m).mp
    (by rw [Nat.cast_add, Nat.cast_one, hrm, neg_add_cancel])
  obtain ⟨σ, hσ⟩ := exists_separableClosureRatAutomorphism_pow_of_unit (N * m) u
  refine ⟨σ, ?_, ?_⟩
  · intro η hη
    have hηNm : η ^ (N * m) = 1 := by rw [pow_mul, hη, one_pow]
    calc
      σ η = η ^ r := hσ η hηNm
      _ = η ^ (r % N) := pow_eq_pow_mod_of_pow_eq_one η hη r
      _ = η ^ (1 % N) := congrArg (fun i : ℕ => η ^ i) hrN
      _ = η := (pow_eq_pow_mod_of_pow_eq_one η hη 1).symm.trans (pow_one η)
  · have hzNm : z ^ (N * m) = 1 := by rw [Nat.mul_comm N m, pow_mul, hz, one_pow]
    have hzne : z ≠ 0 := by
      intro h
      exact zero_ne_one (by simpa only [h, zero_pow hm] using hz)
    have hz1 : z ^ (r + 1) = 1 := by
      obtain ⟨k, hk⟩ := hd
      rw [hk, pow_mul, hz, one_pow]
    calc
      σ z = z ^ r := hσ z hzNm
      _ = z⁻¹ := by
        apply mul_left_cancel₀ hzne
        rw [← pow_succ', hz1, mul_inv_cancel₀ hzne]

/-- Three affine comparison equations at one and two successive powers
of a primitive root determine the coordinate when the three factors
are roots of unity of a common coprime order. -/
theorem eq_of_coprime_root_affine_comparisons
    {K : Type*} [Field K] [CharZero K] {N m : ℕ}
    (hN : N ≠ 0) (hm : 2 < m) (hcop : N.Coprime m)
    {a b ζ η₀ η₁ η₂ : K} (hζ : IsPrimitiveRoot ζ m)
    (hη₀ : η₀ ^ N = 1) (hη₁ : η₁ ^ N = 1) (hη₂ : η₂ ^ N = 1)
    (h₀ : b = η₀ * a + (1 - η₀))
    (h₁ : b = η₁ * a + (1 - η₁) * ζ)
    (h₂ : b = η₂ * a + (1 - η₂) * ζ ^ 2) :
    a = b := by
  have hm0 : m ≠ 0 := by omega
  have hζ1 : ζ ≠ 1 := by
    intro h
    have hd := hζ.dvd_of_pow_eq_one 1 (by simpa only [pow_one] using h)
    exact (Nat.not_le_of_gt (by omega : 1 < m)) (Nat.le_of_dvd Nat.one_pos hd)
  by_cases h01 : η₀ = η₁
  · rw [← h01] at h₁
    have hprod : (1 - η₀) * (ζ - 1) = 0 := by linear_combination h₀ - h₁
    have hη : η₀ = 1 := (sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hζ1))).symm
    simpa only [hη, one_mul, sub_self, add_zero] using h₀.symm
  have d₁ : (η₀ - η₁) * (a - 1) = (1 - η₁) * (ζ - 1) := by
    linear_combination h₁ - h₀
  have d₂ : (η₀ - η₂) * (a - 1) = (1 - η₂) * (ζ ^ 2 - 1) := by
    linear_combination h₂ - h₀
  have hprod : (ζ - 1) *
      ((η₀ - η₂) * (1 - η₁) - (η₀ - η₁) * (1 - η₂) * (ζ + 1)) = 0 := by
    linear_combination (η₀ - η₁) * d₂ - (η₀ - η₂) * d₁
  have hrel : (η₀ - η₂) * (1 - η₁) = (η₀ - η₁) * (1 - η₂) * (ζ + 1) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hζ1))
  let C := algebraicClosure ℚ K
  let ofRoot (x : K) (n : ℕ) (hn : n ≠ 0) (hx : x ^ n = 1) : C :=
    ⟨x, mem_algebraicClosure_iff'.mpr
      (IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by rw [hx]; exact isIntegral_one))⟩
  let z := ofRoot ζ m hm0 hζ.pow_eq_one
  let t₀ := ofRoot η₀ N hN hη₀
  let t₁ := ofRoot η₁ N hN hη₁
  let t₂ := ofRoot η₂ N hN hη₂
  have : IsAlgClosed (SeparableClosure ℚ) := IsAlgClosure.isAlgClosed ℚ
  let f : C →+* SeparableClosure ℚ :=
    (IsAlgClosed.lift : C →ₐ[ℚ] SeparableClosure ℚ).toRingHom
  have hCrel : (t₀ - t₂) * (1 - t₁) = (t₀ - t₁) * (1 - t₂) * (z + 1) :=
    Subtype.ext hrel
  have hfrel : (f t₀ - f t₂) * (1 - f t₁) = (f t₀ - f t₁) * (1 - f t₂) * (f z + 1) := by
    simpa only [map_mul, map_sub, map_add, map_one] using congrArg f hCrel
  have froot (x : K) (n : ℕ) (hn : n ≠ 0) (hx : x ^ n = 1) :
      f (ofRoot x n hn hx) ^ n = 1 := by
    rw [← map_pow, ← map_one f]
    exact congrArg f (Subtype.ext hx)
  obtain ⟨σ, hfix, hσz⟩ := exists_fixing_roots_inverting_anchor hN hm0 hcop
    (f z) (froot ζ m hm0 hζ.pow_eq_one)
  have hσrel := congrArg σ hfrel
  simp only [map_mul, map_sub, map_add, map_one, hσz,
    hfix (f t₀) (froot η₀ N hN hη₀), hfix (f t₁) (froot η₁ N hN hη₁),
    hfix (f t₂) (froot η₂ N hN hη₂)] at hσrel
  have hzf0 : f z ≠ 0 := by
    intro hz
    exact (hζ.ne_zero hm0) (congrArg (fun x : C => (x : K))
      (f.injective (hz.trans (map_zero f).symm)))
  have hzinv : f z ≠ (f z)⁻¹ := by
    intro hz
    have hzpow : f z ^ 2 = 1 := by
      rw [pow_two]
      calc
        f z * f z = f z * (f z)⁻¹ := congrArg (fun x => f z * x) hz
        _ = 1 := mul_inv_cancel₀ hzf0
    have hCpow : z ^ 2 = 1 := f.injective (calc
      f (z ^ 2) = f z ^ 2 := map_pow f z 2
      _ = 1 := hzpow
      _ = f 1 := (map_one f).symm)
    have hKpow : ζ ^ 2 = 1 := congrArg (fun x : C => (x : K)) hCpow
    exact (Nat.not_le_of_gt hm) (Nat.le_of_dvd (by decide) (hζ.dvd_of_pow_eq_one 2 hKpow))
  have hcancel : (f t₀ - f t₁) * (1 - f t₂) * (f z - (f z)⁻¹) = 0 := by
    linear_combination hσrel - hfrel
  have hf01 : f t₀ ≠ f t₁ := fun heq =>
    h01 (congrArg (fun x : C => (x : K)) (f.injective heq))
  have hftwo : 1 - f t₂ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_right (sub_ne_zero.mpr hzinv))).resolve_left
      (sub_ne_zero.mpr hf01)
  have hη : η₂ = 1 := congrArg (fun x : C => (x : K))
    (f.injective ((sub_eq_zero.mp hftwo).symm.trans (map_one f).symm))
  simpa only [hη, one_mul, sub_self, zero_mul, add_zero] using h₂.symm

/-- Use the exact prime-to-order Kummer kernel directly at the three
anchors of an ℓ-power cyclic cover. -/
theorem eq_of_primeToOrder_affine_comparisons
    {K : Type*} [Field K] [CharZero K] {p n : ℕ} (hm : 2 < p ^ n)
    {a b ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ n)) (η₀ η₁ η₂ : Kˣ)
    (hη₀ : IsOfFinOrder η₀ ∧ p.Coprime (orderOf η₀))
    (hη₁ : IsOfFinOrder η₁ ∧ p.Coprime (orderOf η₁))
    (hη₂ : IsOfFinOrder η₂ ∧ p.Coprime (orderOf η₂))
    (h₀ : b = (η₀ : K) * a + (1 - (η₀ : K)))
    (h₁ : b = (η₁ : K) * a + (1 - (η₁ : K)) * ζ)
    (h₂ : b = (η₂ : K) * a + (1 - (η₂ : K)) * ζ ^ 2) :
    a = b := by
  let N := orderOf η₀ * orderOf η₁ * orderOf η₂
  have hN : N ≠ 0 := mul_ne_zero
    (mul_ne_zero hη₀.1.orderOf_pos.ne' hη₁.1.orderOf_pos.ne') hη₂.1.orderOf_pos.ne'
  have hpN : p.Coprime N := (hη₀.2.mul_right hη₁.2).mul_right hη₂.2
  have hroot (x : Kˣ) (hx : orderOf x ∣ N) : (x : K) ^ N = 1 :=
    congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hx)
  have hN₀ : orderOf η₀ ∣ N := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hN₁ : orderOf η₁ ∣ N := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hN₂ : orderOf η₂ ∣ N := dvd_mul_left _ _
  exact eq_of_coprime_root_affine_comparisons hN hm (hpN.symm.pow_right n) hζ
    (hroot η₀ hN₀) (hroot η₁ hN₁) (hroot η₂ hN₂) h₀ h₁ h₂

end AnabelianGeometry.KummerTheory
