/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.DegreeOnePrimes
public import Nyll.GaloisCohomology.FieldTheory.QuadraticShifts
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # Quadratic shifts over number fields -/

public section

universe u

open NumberField IsDedekindDomain AlgebraicNumberTheory.PrimeSelection

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

/-- Reduction modulo a degree-one prime detects the difference of
two algebraic integers by the square class of a product of shifts. -/
theorem eq_of_integral_shift_products_square {x y : 𝓞 K}
    (h : ∀ n : ℤ, IsSquare ((x - n) * (y - n))) : x = y := by
  classical
  have : Infinite (𝓞 K) := Infinite.of_injective ((↑) : ℕ → 𝓞 K) Nat.cast_injective
  by_contra hne
  let I := Ideal.span ({x - y} : Set (𝓞 K))
  have hI : I.absNorm ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (sub_ne_zero.mpr hne))
  obtain ⟨q, hq, hb, P, hP, hd, _⟩ :=
    exists_unramified_degreeOnePrime_not_mem K (Finset.range (I.absNorm + 3))
  have : Fact q.Prime := ⟨hq⟩
  rw [Finset.mem_range, not_lt] at hb
  have hn : P.asIdeal.absNorm = q := by
    rw [← Ideal.absNorm_pow_inertiaDeg (Ideal.span ({(q : ℤ)} : Set ℤ)) P.asIdeal, hd,
      pow_one, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one]
  let F := 𝓞 K ⧸ P.asIdeal
  have hF : Nat.card F = q := (Ideal.absNorm_eq_natCard _).symm.trans hn
  have : Finite F := Nat.finite_of_card_ne_zero (hF.trans_ne hq.ne_zero)
  let : Fintype F := Fintype.ofFinite F
  let e := ZMod.ringEquivOfPrime F hq ((Nat.card_eq_fintype_card).symm.trans hF)
  let r : 𝓞 K →+* ZMod q := e.symm.toRingHom.comp (Ideal.Quotient.mk P.asIdeal)
  have hr : r x = r y := by
    apply FiniteField.eq_of_shift_products_square
    · rw [ringChar.eq (ZMod q) q]
      omega
    intro z
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    simpa only [map_mul, map_sub, map_intCast] using (h n).map r
  have hmem : x - y ∈ P.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub, sub_eq_zero]
    exact e.symm.injective hr)
  have hdiv : P.asIdeal.absNorm ∣ I.absNorm :=
    Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hI) hdiv
  omega

/-- After clearing denominators a single integral shift suffices to
distinguish distinct elements by their quadratic characters. -/
theorem eq_of_shift_products_square {x y : K}
    (h : ∀ d n : ℤ, IsSquare (((d : K) * x - n) * ((d : K) * y - n))) :
    x = y := by
  classical
  obtain ⟨d, hd, hi⟩ := exists_integral_multiples ℤ ℚ ({x, y} : Finset K)
  simp only [zsmul_eq_mul] at hi
  let a : 𝓞 K := ⟨(d : K) * x, hi x (Finset.mem_insert_self _ _)⟩
  let b : 𝓞 K := ⟨(d : K) * y, hi y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have he : a = b := by
    apply eq_of_integral_shift_products_square
    intro n
    let t := (a - n) * (b - n)
    obtain ⟨w, hw⟩ := h d n
    have ht : (t : K) = w * w := by
      change algebraMap (𝓞 K) K ((a - n) * (b - n)) = w * w
      rw [map_mul, map_sub, map_sub, map_intCast]
      exact hw
    have hw' : IsIntegral ℤ w := IsIntegral.of_pow (show 0 < 2 by decide)
      (by rw [sq, ← ht]; exact t.property)
    exact ⟨⟨w, hw'⟩, Subtype.ext ht⟩
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hd : (d : K) ≠ 0) (congrArg Subtype.val he)

end NumberField
