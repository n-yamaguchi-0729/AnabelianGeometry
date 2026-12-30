/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Cyclotomic.Conjugation

/-! # A conjugation test for a single radical -/

public section

universe u

open IntermediateField

namespace Nyll.NeukirchUchida.Cyclotomic

variable {K : Type u} {A : Type*} [Field K] [Field A] [Algebra K A]
    {g t : Gal(A/K)} {n q : ℕ} {v : A}

/-- If the inverse of g acts by the q-th power on the roots of unity,
the expected conjugation law on one radical holds precisely when t fixes
the quotient of that radical by its conjugate. -/
theorem conjugation_iff_fixed_ratio
    (hg : ∀ x : A, x ^ n = 1 → (g⁻¹) x = x ^ q)
    (ht : Fixes t n) (hv : t (v ^ n) = v ^ n) :
    (g⁻¹ * t * g) v = (t ^ q) v ↔ t (g v / v) = g v / v := by
  by_cases h : v = 0
  · simp only [h, map_zero, div_zero]
  let r := t v / v
  have hr : r ^ n = 1 := by
    rw [show r = t v / v from rfl, div_pow, ← map_pow, hv, div_self (pow_ne_zero _ h)]
  have he : t v = r * v := (div_mul_cancel₀ _ h).symm
  have hg' : g (r ^ q) = r := (g.symm_apply_eq.mp (hg _ hr)).symm
  change g.symm (t (g v)) = _ ↔ _
  rw [pow_apply_of_fixed_ratio he (ht _ hr), g.symm_apply_eq, map_mul, hg', map_div₀,
    div_eq_div_iff ((map_ne_zero t).mpr h) h, he, ← mul_assoc, mul_comm (g v),
    mul_left_inj' h]

/-- Conjugation acts on a radical fixed at the level of its n-th power
by the same exponent as on its roots of unity. -/
theorem conjugation_of_fixed_power
    (hg : ∀ x : A, x ^ n = 1 → (g⁻¹) x = x ^ q)
    (ht : Fixes t n) (hv : t (v ^ n) = v ^ n) (hg' : g (v ^ n) = v ^ n) :
    (g⁻¹ * t * g) v = (t ^ q) v := by
  apply (conjugation_iff_fixed_ratio hg ht hv).mpr
  by_cases h : v = 0
  · rw [h, div_zero, map_zero]
  apply ht
  rw [div_pow, ← map_pow, hg', div_self (pow_ne_zero _ h)]

end Nyll.NeukirchUchida.Cyclotomic
