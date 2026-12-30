/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Option

/-! # The global finite boundary correspondence from the original cyclic fibers -/

public section

noncomputable section

namespace AnabelianGeometry.KummerTheory

private def sigmaCyclicBoundaryLabels
    {K I : Type*} [Field K] (n : ℕ) (E : Finset K) (c : I ↪ K)
    (hmem : ∀ i (x : K), x ^ n = c i → x ∈ E)
    (hroot : ∀ x : E, ∃ i, x.val ^ n = c i) : (Σ i, {x : K // x ^ n = c i}) ≃ E := by
  let f (a : Σ i, {x : K // x ^ n = c i}) : E := ⟨a.2.val, hmem a.1 a.2.val a.2.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩ hab
    have hxy : x.val = y.val := congrArg Subtype.val hab
    have h : a = b := c.injective (x.property.symm.trans
      ((congrArg (· ^ n) hxy).trans y.property))
    subst b
    have he : x = y := Subtype.ext hxy
    subst y
    rfl
  · intro x
    obtain ⟨a, ha⟩ := hroot x
    exact ⟨⟨a, ⟨x.val, ha⟩⟩, Subtype.ext rfl⟩

/-- A single label equivalence on the actual finite boundaries is obtained
from the original correspondences of extending places over each finite
base cusp. Its evaluation on every fiber is the supplied one. -/
theorem exists_cyclicBoundaryLabelEquiv
    {K I J : Type*} [Field K] (n : ℕ) (E₁ E₂ : Finset K) (c₁ : I ↪ K) (c₂ : J ↪ K)
    (τ : I ≃ J)
    (hmem₁ : ∀ i (x : K), x ^ n = c₁ i → x ∈ E₁)
    (hmem₂ : ∀ j (x : K), x ^ n = c₂ j → x ∈ E₂)
    (hroot₁ : ∀ x : E₁, ∃ i, x.val ^ n = c₁ i)
    (hroot₂ : ∀ x : E₂, ∃ j, x.val ^ n = c₂ j)
    (e : ∀ i, {x : K // x ^ n = c₁ i} ≃ {y : K // y ^ n = c₂ (τ i)}) :
    ∃ h : E₁ ≃ E₂,
      ∀ i (x : K) (hx : x ^ n = c₁ i),
        h ⟨x, hmem₁ i x hx⟩ = ⟨(e i ⟨x, hx⟩).val, hmem₂ (τ i) _ (e i ⟨x, hx⟩).property⟩ := by
  let a := sigmaCyclicBoundaryLabels n E₁ c₁ hmem₁ hroot₁
  let b := sigmaCyclicBoundaryLabels n E₂ c₂ hmem₂ hroot₂
  let F := Equiv.sigmaCongr (β₁ := fun i => {x : K // x ^ n = c₁ i})
    (β₂ := fun j => {x : K // x ^ n = c₂ j}) τ e
  refine ⟨(a.symm.trans F).trans b, ?_⟩
  intro i x hx
  change b (F (a.symm (a ⟨i, ⟨x, hx⟩⟩))) = _
  rw [a.symm_apply_apply]
  rfl

/-- The comparison of the finite labels extends to a single boundary
equivalence, with the infinite labels matching each other. -/
theorem exists_cyclicBoundaryLabelEquiv_with_infinity
    {K : Type*} (E₁ E₂ : Finset K) (h : E₁ ≃ E₂) :
    ∃ H : Option E₁ ≃ Option E₂,
      H none = none ∧ ∀ x : E₁, H (some x) = some (h x) :=
  ⟨Equiv.optionCongr h, rfl, fun _ => rfl⟩

/-- A single common root scaling preserves the actual finite target boundary
and thus normalizes an entire comparison of the original cover labels. -/
theorem exists_cyclicBoundaryLabelEquiv_rescale
    {K J : Type*} [Field K] (n : ℕ) (E₁ E₂ : Finset K) (c₂ : J → K)
    (hmem₂ : ∀ j (x : K), x ^ n = c₂ j → x ∈ E₂)
    (hroot₂ : ∀ x : E₂, ∃ j, x.val ^ n = c₂ j)
    (h : E₁ ≃ E₂) (w : E₁) (hw : (h w).val ^ n = 1) (hw₀ : (h w).val ≠ 0) :
    ∃ e : E₁ ≃ E₂, ∀ x, (e x).val = (h x).val / (h w).val := by
  let f (x : E₁) : E₂ := ⟨(h x).val / (h w).val, by
    obtain ⟨j, hj⟩ := hroot₂ (h x)
    apply hmem₂ j
    rw [div_pow, hw, div_one]
    exact hj⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro x y hxy
    apply h.injective
    apply Subtype.ext
    exact mul_right_cancel₀ hw₀ ((div_eq_div_iff hw₀ hw₀).mp (congrArg Subtype.val hxy))
  · intro y
    obtain ⟨j, hj⟩ := hroot₂ y
    let y' : E₂ := ⟨y.val * (h w).val, hmem₂ j _ (by rw [mul_pow, hw, mul_one]; exact hj)⟩
    refine ⟨h.symm y', Subtype.ext ?_⟩
    change (h (h.symm y')).val / (h w).val = y.val
    rw [h.apply_symm_apply]
    exact mul_div_cancel_right₀ _ hw₀

end AnabelianGeometry.KummerTheory
