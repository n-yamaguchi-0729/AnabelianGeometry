/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineCoordinateRing

/-! # Localizing the integers inside the rationals -/

@[expose] public section

namespace Rat

/-- Nonzero integer denominators prime to the indicated modulus. -/
def coprimeDenominators (p : ℕ) : Submonoid ℤ where
  carrier := {z | z ≠ 0 ∧ z.natAbs.Coprime p}
  one_mem' := ⟨one_ne_zero, (Nat.coprime_one_left_iff p).mpr trivial⟩
  mul_mem' := by
    rintro a b ⟨ha, ca⟩ ⟨hb, cb⟩
    exact ⟨mul_ne_zero ha hb, by rw [Int.natAbs_mul]; exact ca.mul_left cb⟩

/-- These denominators embed in the denominator set of the fraction field. -/
theorem coprimeDenominators_le (p : ℕ) : coprimeDenominators p ≤ nonZeroDivisors ℤ :=
  fun _ hz => mem_nonZeroDivisors_of_ne_zero hz.1

/-- Use the fraction-field model of localization, with the membership test
given by the denominator in lowest terms. -/
noncomputable def LocalizationAt (p : ℕ) : Subring ℚ :=
  (Localization.subalgebra.ofField ℚ (coprimeDenominators p)
    (coprimeDenominators_le p)).toSubring.copy {q | q.den.Coprime p} (by
      ext q
      change q.den.Coprime p ↔ ∃ (a z : ℤ) (_ : z ∈ coprimeDenominators p),
        q = algebraMap ℤ ℚ a * (algebraMap ℤ ℚ z)⁻¹
      simp only [algebraMap_int_eq, Int.coe_castRingHom, ← div_eq_mul_inv, ← Rat.divInt_eq_div]
      constructor
      · intro h
        exact ⟨q.num, q.den, ⟨Int.natCast_ne_zero.mpr q.den_nz, by
          rw [Int.natAbs_natCast]; exact h⟩, (Rat.num_divInt_den q).symm⟩
      · rintro ⟨a, z, hz, rfl⟩
        exact Nat.Coprime.coprime_dvd_left (Int.natCast_dvd.mp (Rat.den_dvd a z)) hz.2)

namespace LocalizationAt

theorem mem_iff_den_coprime {p : ℕ} (q : ℚ) :
    q ∈ Rat.LocalizationAt p ↔ q.den.Coprime p :=
  Iff.rfl

theorem mem_iff_not_dvd_den {p : ℕ} (hp : p.Prime) (q : ℚ) :
    q ∈ Rat.LocalizationAt p ↔ ¬p ∣ q.den :=
  (mem_iff_den_coprime q).trans (Nat.coprime_comm.trans hp.coprime_iff_not_dvd)

private theorem localized (p : ℕ) :
    IsLocalization (coprimeDenominators p) (Rat.LocalizationAt p) := by
  rw [Rat.LocalizationAt, Subring.copy_eq]
  let S := Localization.subalgebra.ofField ℚ (coprimeDenominators p)
    (coprimeDenominators_le p)
  let e : S ≃ₐ[ℤ] S.toSubring :=
    AlgEquiv.ofCommutes (RingEquiv.refl S)
      (by
        intro z
        rw [algebraMap_int_eq, algebraMap_int_eq]
        rfl)
  exact IsLocalization.isLocalization_of_algEquiv (coprimeDenominators p) e

/-- Its fraction field is independent of the modulus. -/
theorem isFractionRing (p : ℕ) : IsFractionRing (Rat.LocalizationAt p) ℚ := by
  have := localized p
  exact IsFractionRing.isFractionRing_of_isLocalization (coprimeDenominators p)
    (Rat.LocalizationAt p) ℚ (coprimeDenominators_le p)

/-- Principal ideal generation descends from the integers. -/
theorem isPrincipalIdealRing (p : ℕ) : IsPrincipalIdealRing (Rat.LocalizationAt p) := by
  have := localized p
  exact IsLocalization.isPrincipalIdealRing (coprimeDenominators p)

theorem isLocalization {p : ℕ} (hp : p.Prime)
    [(Ideal.span {(p : ℤ)}).IsPrime] :
    IsLocalization.AtPrime (Rat.LocalizationAt p) (Ideal.span {(p : ℤ)}) := by
  have e : (Ideal.span {(p : ℤ)}).primeCompl = coprimeDenominators p := by
    ext z
    change z ∉ Ideal.span {(p : ℤ)} ↔ z ≠ 0 ∧ z.natAbs.Coprime p
    rw [Ideal.mem_span_singleton, Int.natCast_dvd, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact ⟨fun h => ⟨fun hz => h (by rw [hz, Int.natAbs_zero]; exact dvd_zero p), h⟩,
      And.right⟩
  change IsLocalization (Ideal.span {(p : ℤ)}).primeCompl (Rat.LocalizationAt p)
  rw [e]
  exact localized p

private theorem primeIdeal {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)

theorem isUnit_iff_not_dvd_num {p : ℕ} (hp : p.Prime) (x : Rat.LocalizationAt p) :
    IsUnit x ↔ ¬p ∣ (x : ℚ).num.natAbs := by
  have prime := primeIdeal hp
  have loc := isLocalization hp
  let R := Rat.LocalizationAt p
  let d := algebraMap ℤ R ((x : ℚ).den : ℤ)
  have test (z : ℤ) : IsUnit (algebraMap ℤ R z) ↔ ¬p ∣ z.natAbs := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff R (Ideal.span {(p : ℤ)})]
    change z ∉ Ideal.span {(p : ℤ)} ↔ _
    rw [Ideal.mem_span_singleton, Int.natCast_dvd]
  have unit : IsUnit d := (test _).mpr (by
    rw [Int.natAbs_natCast]
    exact (mem_iff_not_dvd_den hp _).mp x.property)
  have num : x * d = algebraMap ℤ R (x : ℚ).num := by
    apply Subtype.ext
    simp only [d, algebraMap_int_eq, map_natCast, MulMemClass.coe_mul, SubringClass.coe_natCast,
      Rat.mul_den_eq_num, eq_intCast, SubringClass.coe_intCast]
  rw [← test, ← num, (Commute.all x d).isUnit_mul_iff]
  exact ⟨fun hx => ⟨hx, unit⟩, And.left⟩

theorem isDiscreteValuationRing (p : ℕ) (hp : p.Prime) :
    IsDiscreteValuationRing (Rat.LocalizationAt p) := by
  have prime := primeIdeal hp
  have loc := isLocalization hp
  have nz : Ideal.span {(p : ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hp.ne_zero)
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ nz _

theorem irreducible_natCast (p : ℕ) (hp : p.Prime) :
    Irreducible ((p : ℕ) : Rat.LocalizationAt p) := by
  have prime := primeIdeal hp
  have loc := isLocalization hp
  have dvr := isDiscreteValuationRing p hp
  refine IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    (Nat.cast_ne_zero.mpr hp.ne_zero) ?_
  exact (IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(p : ℤ)})
    (Rat.LocalizationAt p)).symm.trans (by rw [Ideal.map_span, Set.image_singleton]; rfl)

end LocalizationAt

end Rat
