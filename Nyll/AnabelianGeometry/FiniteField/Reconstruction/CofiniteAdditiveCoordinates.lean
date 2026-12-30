/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Order.Filter.Cofinite

/-!
# Additive coordinates from a cofinite sum relation

The two exceptional sets need not be uniform. A fixed translation can
be tested by two good first coordinates and a cofinite set of second
coordinates. This determines that translation on the entire group.
-/

public section

namespace AnabelianGeometry.FiniteField

open Filter

variable {K L : Type*} [AddCommGroup K] [Infinite K] [AddCommGroup L]

omit [Infinite K] in
private theorem cofinite_translate (t : K) : Tendsto (fun x => x + t) cofinite cofinite :=
  (show Function.Injective (fun x => x + t) from fun _ _ e => add_right_cancel e).tendsto_cofinite

/-- An injective map whose generic pair sums depend only on the
corresponding sums in the source is affine additive off a finite set. -/
theorem exists_addHom_of_cofinite_sum (f H : K → L) (hf : Function.Injective f)
    (h : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, f x + f y = H (x + y)) :
    ∃ (A : K →+ L) (a : L), Function.Injective A ∧ ∀ᶠ x in cofinite, f x = A x + a := by
  have diff (x t : K) (hx : ∀ᶠ y in cofinite, f x + f y = H (x + y))
      (ht : ∀ᶠ y in cofinite, f (x + t) + f y = H (x + t + y)) :
      ∀ᶠ y in cofinite, f (y + t) - f y = f (x + t) - f x := by
    filter_upwards [ht, (cofinite_translate t).eventually hx] with y hy hy'
    change f x + f (y + t) = H (x + (y + t)) at hy'
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (f x), hy', hy, add_assoc, add_comm t y]
  have exists_diff (t : K) : ∃ d : L, ∀ᶠ y in cofinite, f (y + t) - f y = d := by
    obtain ⟨x, hx, ht⟩ := (h.and ((cofinite_translate t).eventually h)).exists
    exact ⟨_, diff x t hx ht⟩
  choose D hD using exists_diff
  have hsum (s t : K) : D (s + t) = D s + D t := by
    obtain ⟨y, hy, hs, ht⟩ :=
      ((hD (s + t)).and ((hD s).and ((cofinite_translate s).eventually (hD t)))).exists
    change f (y + s + t) - f (y + s) = D t at ht
    rw [← hy, ← hs, ← ht, ← add_assoc, add_comm (_ - _) (_ - _), sub_add_sub_cancel]
  let A : K →+ L := AddMonoidHom.mk' D hsum
  obtain ⟨x, hx⟩ := h.exists
  refine ⟨A, f x - A x, ?_, ?_⟩
  · intro s t e
    obtain ⟨y, hs, ht⟩ := ((hD s).and (hD t)).exists
    exact add_left_cancel (hf (sub_left_inj.mp (hs.trans (e.trans ht.symm))))
  · filter_upwards [h] with z hz
    have ht := diff x (z - x) hx (by rwa [add_sub_cancel])
    obtain ⟨y, hy, he⟩ := (ht.and (hD (z - x))).exists
    have eq : f z - f x = A (z - x) := by
      rw [add_sub_cancel] at hy
      exact hy.symm.trans he
    rw [map_sub] at eq
    rw [← sub_add_cancel (f z) (f x), eq, sub_add_eq_add_sub, add_sub_assoc]

end AnabelianGeometry.FiniteField
