/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.GroupWithZero.Equiv
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Additivity from a cofinite affine identity on constants

A multiplicative equivalence of infinite fields is additive if its values on
`1 + x` are one fixed affine expression in its values on `x`, outside a finite
set. Inversion identifies the two coefficients. Associativity of three-term
sums forces their common value to be one. Cofinite translation identities then
give additivity at every pair. The argument is independent of characteristic.
-/

@[expose] public section

open Filter

namespace AnabelianGeometry.FunctionField

/-- The cofinite affine identity arising from three boundary values forces
additivity on all constants. Neither coefficient normalization nor additivity
at exceptional points is an input. -/
theorem map_add_of_eventually_one_add_affine
    {K L : Type*} [Field K] [Field L] [Infinite K]
    (θ : K ≃* L) (A B : L)
    (h : ∀ᶠ x in cofinite, θ (1 + x) = A + B * θ x) :
    ∀ z w : K, θ (z + w) = θ z + θ w := by
  have hdiv (t : K) (ht : t ≠ 0) : Function.Injective (fun x : K => x / t) := by
    intro a b hab
    simpa only [div_mul_cancel₀ a ht, div_mul_cancel₀ b ht] using congrArg (fun y : K => y * t) hab
  have hinv : Function.Injective (fun x : K => x⁻¹) := by
    intro a b hab
    simpa only [inv_inv] using congrArg (fun y : K => y⁻¹) hab
  obtain ⟨x, ⟨⟨hx, hxi⟩, hx0⟩, hx1⟩ :=
    (((h.and (hinv.tendsto_cofinite.eventually h)).and (eventually_cofinite_ne (0 : K))).and
      (eventually_cofinite_ne (1 : K))).exists
  have hθx0 : θ x ≠ 0 := by
    intro hz
    exact hx0 (θ.injective (hz.trans (map_zero θ).symm))
  have hθx1 : θ x ≠ 1 := by
    intro hz
    exact hx1 (θ.injective (hz.trans (map_one θ).symm))
  have hcoeff : A * θ x + B = A + B * θ x := by
    calc
      A * θ x + B = (A + B * (θ x)⁻¹) * θ x := by
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hθx0, mul_one]
      _ = θ (1 + x⁻¹) * θ x := by rw [hxi, map_inv₀]
      _ = θ ((1 + x⁻¹) * x) := (map_mul θ _ _).symm
      _ = θ (1 + x) := by
        rw [add_mul, one_mul, inv_mul_cancel₀ hx0, add_comm]
      _ = A + B * θ x := hx
  have hAB : A = B := by
    have hz : (A - B) * (θ x - 1) = 0 := by
      calc
        (A - B) * (θ x - 1) = (A * θ x + B) - (A + B * θ x) := by ring
        _ = 0 := sub_eq_zero.mpr hcoeff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hθx1))
  have hAffine : ∀ᶠ x in cofinite, θ (1 + x) = A * (1 + θ x) :=
    h.mono fun x hx => by
      calc
        θ (1 + x) = A + B * θ x := hx
        _ = A * (1 + θ x) := by rw [← hAB]; ring
  have hA0 : A ≠ 0 := by
    intro hz
    obtain ⟨y, hy, hyne⟩ := (hAffine.and (eventually_cofinite_ne (-1 : K))).exists
    have hzero : θ (1 + y) = θ 0 := by rw [hy, hz, zero_mul, map_zero]
    have hyzero : (1 : K) + y = 0 := θ.injective hzero
    exact hyne (add_left_cancel (hyzero.trans (add_neg_cancel (1 : K)).symm))
  have hscaled (z w : K) (hw : w ≠ 0)
      (hz : θ (1 + z / w) = A * (1 + θ (z / w))) :
      θ (z + w) = A * (θ z + θ w) := by
    have hθw : θ w ≠ 0 := by
      intro ht
      exact hw (θ.injective (ht.trans (map_zero θ).symm))
    calc
      θ (z + w) = θ ((1 + z / w) * w) := by
        rw [add_mul, one_mul, div_mul_cancel₀ z hw, add_comm]
      _ = θ (1 + z / w) * θ w := map_mul θ _ _
      _ = A * (1 + θ z / θ w) * θ w := by rw [hz, map_div₀]
      _ = A * (θ w + θ z) := by
        rw [mul_assoc, add_mul, one_mul, div_mul_cancel₀ (θ z) hθw]
      _ = A * (θ z + θ w) := by rw [add_comm]
  obtain ⟨t, ht0, ht1⟩ :=
    ((eventually_cofinite_ne (0 : K)).and (eventually_cofinite_ne (1 : K))).exists
  have hθt1 : θ t ≠ 1 := by
    intro hz
    exact ht1 (θ.injective (hz.trans (map_one θ).symm))
  have honeDiv : Function.Injective (fun y : K => (1 + y) / t) := by
    intro a b hab
    exact add_left_cancel (hdiv t ht0 hab)
  have haddt : Function.Injective (fun y : K => y + t) := by
    intro a b hab
    exact add_right_cancel hab
  obtain ⟨y, ⟨⟨hy, hyt⟩, h1yt⟩, hyplus⟩ :=
    (((hAffine.and ((hdiv t ht0).tendsto_cofinite.eventually hAffine)).and
      (honeDiv.tendsto_cofinite.eventually hAffine)).and
      (haddt.tendsto_cofinite.eventually hAffine)).exists
  have hytAdd := hscaled y t ht0 hyt
  have h1ytAdd := hscaled (1 + y) t ht0 h1yt
  have hassoc : A * (A * (1 + θ y) + θ t) = A * (1 + A * (θ y + θ t)) := by
    calc
      A * (A * (1 + θ y) + θ t) = θ ((1 + y) + t) := by rw [h1ytAdd, hy]
      _ = θ (1 + (y + t)) := congrArg θ (add_assoc _ _ _)
      _ = A * (1 + A * (θ y + θ t)) := by rw [hyplus, hytAdd]
  have hAone : A = 1 := by
    have hz : A * (A - 1) * (1 - θ t) = 0 := by
      calc
        A * (A - 1) * (1 - θ t) =
            A * (A * (1 + θ y) + θ t) - A * (1 + A * (θ y + θ t)) := by ring
        _ = 0 := sub_eq_zero.mpr hassoc
    have hleft : A * (A - 1) = 0 :=
      (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hθt1.symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hleft).resolve_left hA0)
  have htranslate (a : K) : ∀ᶠ y in cofinite, θ (y + a) = θ y + θ a := by
    by_cases ha : a = 0
    · subst a
      exact Filter.Eventually.of_forall (fun y => by rw [add_zero, map_zero, add_zero])
    · exact ((hdiv a ha).tendsto_cofinite.eventually hAffine).mono fun y hy => by
        simpa only [hAone, one_mul] using hscaled y a ha hy
  intro z w
  have haddz : Function.Injective (fun y : K => y + z) := by
    intro a b hab
    exact add_right_cancel hab
  obtain ⟨y, ⟨hyz, hyzw⟩, hysum⟩ :=
    (((htranslate z).and (haddz.tendsto_cofinite.eventually (htranslate w))).and
      (htranslate (z + w))).exists
  have hcancel : θ y + (θ z + θ w) = θ y + θ (z + w) := by
    calc
      θ y + (θ z + θ w) = (θ y + θ z) + θ w := (add_assoc _ _ _).symm
      _ = θ (y + z) + θ w := by rw [hyz]
      _ = θ ((y + z) + w) := hyzw.symm
      _ = θ (y + (z + w)) := congrArg θ (add_assoc _ _ _)
      _ = θ y + θ (z + w) := hysum
  exact (add_left_cancel hcancel).symm

/-- Three distinct values in the same transported affine pencil force
additivity. The cofinite one-variable identity is derived internally by an
explicit invertible change of parameter; it is not another premise. -/
theorem map_add_of_eventually_three_affine_values
    {K L : Type*} [Field K] [Field L] [Infinite K]
    (θ : K ≃* L) (a b c : K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ᶠ t in cofinite, ∃ A B : L,
      θ (a + t) = A * θ a + B ∧ θ (b + t) = A * θ b + B ∧
      θ (c + t) = A * θ c + B) :
    ∀ z w : K, θ (z + w) = θ z + θ w := by
  let d : K := a - b
  let k : K := (c - b) / (a - c)
  let μ : K := (a - c) / d
  let r : L := (θ c - θ b) / (θ a - θ b)
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  have hac0 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hcb0 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hk : k ≠ 0 := div_ne_zero hcb0 hac0
  have hμ : μ ≠ 0 := div_ne_zero hac0 hd
  have hθab : θ a - θ b ≠ 0 := sub_ne_zero.mpr (fun hz => hab (θ.injective hz))
  have hθk : θ k ≠ 0 := fun hz => hk (θ.injective (hz.trans (map_zero θ).symm))
  have hθμ : θ μ ≠ 0 := fun hz => hμ (θ.injective (hz.trans (map_zero θ).symm))
  have hr : r * (θ a - θ b) = θ c - θ b := div_mul_cancel₀ _ hθab
  have hμd : μ * d = a - c := div_mul_cancel₀ _ hd
  have hkac : k * (a - c) = c - b := div_mul_cancel₀ _ hac0
  have hμkd : μ * k * d = c - b := by
    calc
      μ * k * d = k * (μ * d) := by ring
      _ = c - b := by rw [hμd, hkac]
  have hμsum : μ * (1 + k) = 1 := by
    apply mul_left_cancel₀ hd
    calc
      d * (μ * (1 + k)) = μ * d + μ * k * d := by ring
      _ = (a - c) + (c - b) := by rw [hμd, hμkd]
      _ = d * 1 := by dsimp only [d]; ring
  let τ : K → K := fun z => k * d * (z - k)⁻¹ - b
  have hτ : Function.Injective τ := by
    intro x y hxy
    have hm := congrArg (fun q : K => q + b) hxy
    dsimp only [τ] at hm
    simp only [sub_add_cancel] at hm
    have hi : (x - k)⁻¹ = (y - k)⁻¹ := mul_left_cancel₀ (mul_ne_zero hk hd) hm
    have hsub := congrArg (fun q : K => q⁻¹) hi
    simp only [inv_inv] at hsub
    simpa only [sub_add_cancel] using congrArg (fun q : K => q + k) hsub
  have hparam : ∀ᶠ z in cofinite, ∃ A B : L,
      θ (a + τ z) = A * θ a + B ∧ θ (b + τ z) = A * θ b + B ∧
      θ (c + τ z) = A * θ c + B := hτ.tendsto_cofinite.eventually h
  apply map_add_of_eventually_one_add_affine θ ((1 - r) / θ μ) (r / (θ k * θ μ))
  exact (hparam.and (eventually_cofinite_ne k)).mono fun z hz => by
    obtain ⟨⟨A, B, ha, hb, hc⟩, hzk⟩ := hz
    have hden : z - k ≠ 0 := sub_ne_zero.mpr hzk
    have hbt : b + τ z = k * d * (z - k)⁻¹ := by dsimp only [τ]; ring
    have hbt0 : b + τ z ≠ 0 := by
      rw [hbt]
      exact mul_ne_zero (mul_ne_zero hk hd) (inv_ne_zero hden)
    have hθbt : θ (b + τ z) ≠ 0 :=
      fun ht => hbt0 (θ.injective (ht.trans (map_zero θ).symm))
    have hfactor : (z - k) * (b + τ z) = k * d := by
      rw [hbt]
      calc
        (z - k) * (k * d * (z - k)⁻¹) = k * d * ((z - k) * (z - k)⁻¹) := by ring
        _ = k * d := by rw [mul_inv_cancel₀ hden, mul_one]
    have haval : a + τ z = (z / k) * (b + τ z) := by
      apply mul_left_cancel₀ hk
      calc
        k * (a + τ z) = k * d + k * (b + τ z) := by dsimp only [d]; ring
        _ = (z - k) * (b + τ z) + k * (b + τ z) := by rw [hfactor]
        _ = z * (b + τ z) := by ring
        _ = ((z / k) * k) * (b + τ z) := by rw [div_mul_cancel₀ z hk]
        _ = k * ((z / k) * (b + τ z)) := by ring
    have hcval : c + τ z = μ * (1 + z) * (b + τ z) := by
      calc
        c + τ z = (c - b) + (b + τ z) := by ring
        _ = μ * k * d + μ * (1 + k) * (b + τ z) := by rw [hμkd, hμsum, one_mul]
        _ = μ * (k * d + (1 + k) * (b + τ z)) := by ring
        _ = μ * ((z - k) * (b + τ z) + (1 + k) * (b + τ z)) := by rw [hfactor]
        _ = μ * (1 + z) * (b + τ z) := by ring
    have hrelation : θ (c + τ z) = r * θ (a + τ z) + (1 - r) * θ (b + τ z) := by
      calc
        θ (c + τ z) = A * θ c + B := hc
        _ = A * (r * (θ a - θ b) + θ b) + B := by rw [hr, sub_add_cancel]
        _ = r * (A * θ a + B) + (1 - r) * (A * θ b + B) := by ring
        _ = r * θ (a + τ z) + (1 - r) * θ (b + τ z) := by rw [ha, hb]
    have hrelation' : θ μ * θ (1 + z) * θ (b + τ z) =
        r * (θ z / θ k) * θ (b + τ z) + (1 - r) * θ (b + τ z) := by
      simpa only [hcval, haval, map_mul, map_div₀, mul_assoc] using hrelation
    have hcancel : θ μ * θ (1 + z) = r * (θ z / θ k) + (1 - r) := by
      apply mul_right_cancel₀ hθbt
      calc
        (θ μ * θ (1 + z)) * θ (b + τ z) =
            r * (θ z / θ k) * θ (b + τ z) + (1 - r) * θ (b + τ z) := hrelation'
        _ = (r * (θ z / θ k) + (1 - r)) * θ (b + τ z) := by ring
    apply mul_left_cancel₀ hθμ
    calc
      θ μ * θ (1 + z) = r * (θ z / θ k) + (1 - r) := hcancel
      _ = θ μ * ((1 - r) / θ μ + (r / (θ k * θ μ)) * θ z) := by
        field_simp [hθμ, hθk]
        ring

end AnabelianGeometry.FunctionField
