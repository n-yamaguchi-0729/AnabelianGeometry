/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilMultiplicativeRigidity
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilShiftedMarks

/-!
# Additivity from evaluation at another pair of places

At a second pair with respective coordinates u and one, translating
a coordinate by t gives the normalized projectivity (u − t)/(1 − t).
-/

public section

namespace AlgebraicCurve.Modulus.MatchesNormalizedValues

open AnabelianGeometry.FiniteField.Pencil

variable {K F G : Type*} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]

private theorem shifted_value {r : Place K F} {x : F} {u t : K}
    (ht : t ≠ 1) (hr : r.HasValue x u) :
    r.HasValue ((x - algebraMap K F t) / algebraMap K F (1 - t)) (switch u t) := by
  have hv := (hr.sub (r.hasValue_algebraMap t)).mul
    ((r.hasValue_algebraMap (1 - t)).inv (sub_ne_zero.mpr ht.symm))
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hv
  rw [switch, ← neg_div_neg_eq (t - u) (t - 1), neg_sub, neg_sub]
  exact hv

private theorem shifted_one {r : Place K F} {x : F} {t : K}
    (ht : t ≠ 1) (hr : r.HasValue x 1) :
    r.HasValue ((x - algebraMap K F t) / algebraMap K F (1 - t)) 1 := by
  have hv := shifted_value ht hr
  rw [switch, div_self (sub_ne_zero.mpr ht)] at hv
  exact hv

private theorem shifted_order {s : Place K F} {x : F} {t : K}
    (ht : t ≠ 1) (hs : s.HasValue x 1) (w : Place K F) :
    w.ord ((x - algebraMap K F t) / algebraMap K F (1 - t)) = w.ord (x - algebraMap K F t) := by
  have hn := (hs.sub (s.hasValue_algebraMap t)).ne_zero (sub_ne_zero.mpr ht.symm)
  have hz := (s.hasValue_algebraMap (1 - t)).ne_zero (sub_ne_zero.mpr ht.symm)
  rw [div_eq_mul_inv, w.ord_mul hn (inv_ne_zero hz), w.ord_inv, w.ord_algebraMap,
    neg_zero, add_zero]

/-- Comparing divisors of translates using the second marked pair forces
a multiplicative bijection to be additive, also in characteristic two. -/
theorem map_add_of_second_pair [Infinite K] {e : Place K F ≃ Place K G}
    {r s : Place K F} {ρ : K ≃* K} (h : MatchesNormalizedValues e r s ρ)
    {u : K} (hu : u ≠ 1) (hu₀ : u ≠ 0) {x : F} {y : G}
    (hr : r.HasValue x u) (hs : s.HasValue x 1)
    (hr' : (e r).HasValue y (ρ u)) (hs' : (e s).HasValue y 1)
    (ho : ∀ t : K, ∀ v : Place K F,
      (e v).ord (y - algebraMap K G (ρ t)) = v.ord (x - algebraMap K F t)) :
    ∀ a b, ρ (a + b) = ρ a + ρ b := by
  apply map_add_of_switch ρ hu hu₀
  intro t
  by_cases ht : t = 1
  · rw [ht, map_one, switch, sub_self, div_zero, map_zero, switch, sub_self, div_zero]
  by_cases htu : t = u
  · rw [htu, switch, sub_self, zero_div, map_zero, switch, sub_self, zero_div]
  have ht' : ρ t ≠ 1 := fun he => ht (ρ.injective (he.trans (map_one ρ).symm))
  have htu' : ρ t ≠ ρ u := ρ.injective.ne htu
  exact h _ _ _ _ (div_ne_zero (sub_ne_zero.mpr htu) (sub_ne_zero.mpr ht))
    (div_ne_zero (sub_ne_zero.mpr htu') (sub_ne_zero.mpr ht'))
    (shifted_value ht hr) (shifted_one ht hs) (shifted_value ht' hr') (shifted_one ht' hs')
    (fun v => by rw [shifted_order ht hs, shifted_order ht' hs', ho])

end AlgebraicCurve.Modulus.MatchesNormalizedValues
