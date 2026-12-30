/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.RamificationDetection
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Ring

/-!
# Recovering the field map on a canonical pencil

The two affine charts in *Detecting ramification from sets of points on Jacobians*.
-/

public section

namespace AnabelianGeometry.FiniteField

open Filter

/-- Compatibility with inversion off a finite set forces both translations to
vanish and the first coordinate to be a scalar multiple of a field embedding. -/
theorem fieldMap_of_affine_inverse_coordinates {K L : Type*} [Field K] [Infinite K] [Field L]
    (A B : K →+ L) (hA : Function.Injective A) (ho : (2 : L) ≠ 0) (a b : L)
    (h : ∀ᶠ t in cofinite, B t⁻¹ + b = (A t + a)⁻¹) :
    a = 0 ∧ b = 0 ∧ ∃ σ : K →+* L, ∀ t, A t = σ t * A 1 := by
  have neg : Function.Injective (fun t : K => -t) := fun _ _ e => neg_injective e
  have nz : ∀ᶠ t in cofinite, A t + a ≠ 0 := by
    filter_upwards [hA.tendsto_cofinite.eventually (eventually_cofinite_ne (-a))] with t ht
    exact fun e => ht (eq_neg_of_add_eq_zero_left e)
  have prod : ∀ᶠ t in cofinite, (B t⁻¹ + b) * (A t + a) = 1 := by
    filter_upwards [h, nz] with t ht hn
    rw [ht, inv_mul_cancel₀ hn]
  have fixed : ∀ᶠ t in cofinite, b * (a ^ 2 - A t ^ 2) = a := by
    filter_upwards [prod, neg.tendsto_cofinite.eventually prod] with t hp hm
    change (B (-t)⁻¹ + b) * (A (-t) + a) = 1 at hm
    rw [inv_neg, map_neg, map_neg] at hm
    apply mul_left_cancel₀ ho
    calc
      _ = ((B t⁻¹ + b) * (A t + a)) * (-A t + a) +
          ((-B t⁻¹ + b) * (-A t + a)) * (A t + a) := by ring
      _ = _ := by rw [hp, hm]; ring
  obtain ⟨x, hx⟩ := fixed.exists
  have hb : b = 0 := by
    by_contra hn
    obtain ⟨y, hy, hne, hneg⟩ :=
      (fixed.and ((eventually_cofinite_ne x).and (eventually_cofinite_ne (-x)))).exists
    have e := sub_right_inj.mp (mul_left_cancel₀ hn (hy.trans hx.symm))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with he | he
    · exact hne (hA he)
    · exact hneg (hA (he.trans (map_neg A x).symm))
  have ha : a = 0 := by rw [hb, zero_mul] at hx; exact hx.symm
  have hi : ∀ᶠ t in cofinite, B t⁻¹ = (A t)⁻¹ := by simpa only [ha, hb, add_zero] using h
  have h1 : A 1 ≠ 0 := fun e => one_ne_zero (hA (e.trans A.map_zero.symm))
  let σ : K →+* L :=
    { toFun := fun t => A t / A 1
      map_zero' := by rw [map_zero, zero_div]
      map_one' := div_self h1
      map_add' := fun x y => by rw [map_add, add_div]
      map_mul' := fun x y => by
        rw [div_mul_div_comm, ← mul_of_cofinite_inverse_coordinates A B hA ho hi x y,
          mul_div_mul_right _ _ h1] }
  exact ⟨ha, hb, σ, fun t => (div_mul_cancel₀ (A t) h1).symm⟩

end AnabelianGeometry.FiniteField
