/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.GroupWithZero.Equiv
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring

/-! # A multiplicative coordinate from a cofinite product relation -/

public section

open Filter

namespace AnabelianGeometry.FiniteField

variable {K L : Type*} [Field K] [Infinite K] [Field L]

omit [Infinite K] in
private theorem cofinite_mul_left {a : K} (ha : a ≠ 0) :
    Tendsto (fun x : K => a * x) cofinite cofinite :=
  (show Function.Injective (fun x => a * x) from
    fun _ _ h => mul_left_cancel₀ ha h).tendsto_cofinite

private theorem exists_eventual_scale (f : K ≃ L) (g h : K → L)
    (hp : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, f x * g y = h (x * y)) (a : K) :
    ∃ d : L, (a = 0 → d = 0) ∧ (a ≠ 0 → ∀ᶠ y in cofinite, g (a * y) = d * g y) := by
  by_cases ha : a = 0
  · exact ⟨0, fun _ => rfl, fun h => (h ha).elim⟩
  have hf := f.injective.tendsto_cofinite.eventually (eventually_cofinite_ne (0 : L))
  have ht := cofinite_mul_left ha
  obtain ⟨x, hx, hax, hfx⟩ := (hp.and ((ht.eventually hp).and hf)).exists
  refine ⟨f (a * x) / f x, fun h => (ha h).elim, fun _ => ?_⟩
  filter_upwards [hax, ht.eventually hx] with y hy hy'
  change f x * g (a * y) = h (x * (a * y)) at hy'
  change f (a * x) * g y = h (a * x * y) at hy
  rw [div_mul_eq_mul_div, eq_div_iff hfx, mul_comm, hy', hy, mul_left_comm, mul_assoc]

private theorem exists_scale_hom (f : K ≃ L) (g h : K → L)
    (hg : ∀ᶠ y in cofinite, g y ≠ 0)
    (hp : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, f x * g y = h (x * y)) :
    ∃ σ : K →*₀ L, ∀ a : K, a ≠ 0 → ∀ᶠ y in cofinite, g (a * y) = σ a * g y := by
  choose σ hzero hs using exists_eventual_scale f g h hp
  have hz := hzero 0 rfl
  have ho : σ 1 = 1 := by
    obtain ⟨y, hy, he⟩ := (hg.and (hs 1 one_ne_zero)).exists
    rw [one_mul] at he
    exact mul_right_cancel₀ hy (he.symm.trans (one_mul (g y)).symm)
  have hm (a b : K) : σ (a * b) = σ a * σ b := by
    by_cases ha : a = 0
    · rw [ha, zero_mul, hz, zero_mul]
    by_cases hb : b = 0
    · rw [hb, mul_zero, hz, mul_zero]
    obtain ⟨y, hy, ha', hb', hab⟩ :=
      (hg.and (((cofinite_mul_left hb).eventually (hs a ha)).and
        ((hs b hb).and (hs (a * b) (mul_ne_zero ha hb))))).exists
    change g (a * (b * y)) = σ a * g (b * y) at ha'
    apply mul_right_cancel₀ hy
    rw [← hab, mul_assoc a b, ha', hb', mul_assoc]
  exact ⟨{ toFun := σ, map_zero' := hz, map_one' := ho, map_mul' := hm }, hs⟩

private theorem cofinite_scale_bijective (f : K ≃ L) (σ : K →*₀ L) (c : L) (hc : c ≠ 0)
    (he : ∀ᶠ x in cofinite, f x = c * σ x) : Function.Bijective σ := by
  constructor
  · intro a b hab
    by_cases ha : a = 0
    · exact ha.trans ((map_eq_zero σ).mp (hab.symm.trans ((congrArg σ ha).trans
        (map_zero σ)))).symm
    have hb : b ≠ 0 := (map_ne_zero σ).mp (hab ▸ (map_ne_zero σ).mpr ha)
    obtain ⟨t, ht, hx, hy⟩ := ((eventually_cofinite_ne (0 : K)).and
      (((cofinite_mul_left ha).eventually he).and ((cofinite_mul_left hb).eventually he))).exists
    apply mul_right_cancel₀ ht
    apply f.injective
    change f (a * t) = c * σ (a * t) at hx
    change f (b * t) = c * σ (b * t) at hy
    rw [hx, hy, map_mul, map_mul, hab]
  · intro a
    by_cases ha : a = 0
    · exact ⟨0, (map_zero σ).trans ha.symm⟩
    let u := fun t => f.symm (a * f t)
    have hu : Function.Injective u :=
      fun _ _ h => f.injective (mul_left_cancel₀ ha (f.symm.injective h))
    obtain ⟨t, ht, hx, hy⟩ := ((eventually_cofinite_ne (0 : K)).and
      (he.and (hu.tendsto_cofinite.eventually he))).exists
    have hf : f (u t) = a * f t := f.apply_symm_apply _
    refine ⟨u t / t, ?_⟩
    rw [map_div₀, div_eq_iff ((map_ne_zero σ).mpr ht)]
    apply mul_left_cancel₀ hc
    rw [← hy, hf, hx, mul_left_comm]

/-- A product relation holding for all but finitely many first coordinates and
then all but finitely many second coordinates determines a multiplicative equivalence.
The first coordinate agrees with it up to scale, and every dilation acts on the
second coordinate by the corresponding scalar. -/
theorem exists_mulEquiv_of_cofinite_product (f : K ≃ L) (g h : K → L)
    (hg : ∀ᶠ y in cofinite, g y ≠ 0)
    (hp : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, f x * g y = h (x * y)) :
    ∃ (σ : K ≃* L) (c : L), c ≠ 0 ∧
      (∀ᶠ x in cofinite, f x = c * σ x) ∧
      ∀ a : K, a ≠ 0 → ∀ᶠ y in cofinite, g (a * y) = σ a * g y := by
  obtain ⟨σ, hs⟩ := exists_scale_hom f g h hg hp
  have hf := f.injective.tendsto_cofinite.eventually (eventually_cofinite_ne (0 : L))
  obtain ⟨b, hb, hfb, hpb⟩ := ((eventually_cofinite_ne (0 : K)).and (hf.and hp)).exists
  let c := f b / σ b
  have hc : c ≠ 0 := div_ne_zero hfb ((map_ne_zero σ).mpr hb)
  have he : ∀ᶠ x in cofinite, f x = c * σ x := by
    filter_upwards [eventually_cofinite_ne (0 : K), hp] with x hx hpx
    have ha := div_ne_zero hx hb
    obtain ⟨y, hy, hxy, hby, hsy⟩ := (hg.and (hpx.and
      (((cofinite_mul_left ha).eventually hpb).and (hs _ ha)))).exists
    change f b * g (x / b * y) = h (b * (x / b * y)) at hby
    rw [← mul_assoc b, mul_div_cancel₀ _ hb, hsy, map_div₀] at hby
    apply mul_right_cancel₀ hy
    rw [hxy, ← hby]
    unfold c
    ring
  exact ⟨MulEquiv.ofBijective σ (cofinite_scale_bijective f σ c hc he), c, hc, he, hs⟩

end AnabelianGeometry.FiniteField
