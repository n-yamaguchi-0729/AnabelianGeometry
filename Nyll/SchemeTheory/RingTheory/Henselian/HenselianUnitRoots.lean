/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import StacksFrontier.RingTheory.DiscreteValuationRing.StrictlyHenselianKummerUnits

/-!
# Prime-to-residue-characteristic unit roots in strictly local rings

A residue root of a unit lifts by Hensel's lemma because the derivative of
the power polynomial is a unit. No completeness or finite residue field
hypothesis is needed.
-/

@[expose] public section

namespace HenselianLocalRing

open scoped BigOperators

/-- In a Henselian local ring, taking a power with unit exponent is surjective
on units congruent to one modulo any ideal contained in the maximal ideal.
The lifted root retains the original ideal, including every positive power
of the maximal ideal. -/
theorem units_pow_root_of_sub_one_mem
    (R : Type*) [CommRing R] [IsLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R)
    (n : ℕ) (hn : IsUnit (n : R)) (u : Rˣ) (hu : (u : R) - 1 ∈ I) :
    ∃ v : Rˣ, (v : R) - 1 ∈ I ∧ v ^ n = u := by
  let : HenselianLocalRing R :=
    { toIsLocalRing := inferInstance
      is_henselian := fun f hf a hroot hder =>
        HenselianRing.is_henselian f hf a hroot
          (hder.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))) }
  have hured : IsLocalRing.residue R (u : R) = 1 := by
    simpa only [map_sub, map_one, sub_eq_zero] using
      (IsLocalRing.residue_eq_zero_iff ((u : R) - 1)).mpr (hI hu)
  obtain ⟨b, hbpow, hbred⟩ := Stacks.StrictlyHenselianKummer.exists_pow_eq_of_residue
    R hn (u : R) 1 (by rw [map_one, one_pow, hured]) isUnit_one
  rw [map_one] at hbred
  let S : R := ∑ i ∈ Finset.range n, b ^ i
  have hSred : IsLocalRing.residue R S = (n : IsLocalRing.ResidueField R) := by
    simp only [S, map_sum, map_pow, hbred, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  have hSunit : IsUnit S := isUnit_of_map_unit (IsLocalRing.residue R) S (by
    rw [hSred]
    simpa only [map_natCast] using hn.map (IsLocalRing.residue R))
  obtain ⟨w, hw⟩ := hSunit
  have hmul : (w : R) * (b - 1) ∈ I := by
    rw [hw]
    change (∑ i ∈ Finset.range n, b ^ i) * (b - 1) ∈ I
    rw [geom_sum_mul, hbpow]
    exact hu
  have hbI : b - 1 ∈ I := by
    have h := I.mul_mem_left ((w⁻¹ : Rˣ) : R) hmul
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using h
  have hbu : IsUnit b := isUnit_of_map_unit (IsLocalRing.residue R) b (by
    rw [hbred]
    exact isUnit_one)
  obtain ⟨v, hv⟩ := hbu
  refine ⟨v, ?_, Units.ext ?_⟩
  · rw [hv]
    exact hbI
  · change (v : R) ^ n = (u : R)
    rw [hv]
    exact hbpow

/-- On a Henselian local ring with separably closed residue field,
the nth-power map on units is surjective whenever n is a unit. -/
theorem units_pow_surjective_of_isSepClosed
    (R : Type*) [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    (n : ℕ) (hn : IsUnit (n : R)) :
    Function.Surjective (fun u : Rˣ => u ^ n) := by
  intro u
  have hn0 : n ≠ 0 := fun h => hn.ne_zero (by rw [h, Nat.cast_zero])
  obtain ⟨b, hbpow⟩ := Stacks.StrictlyHenselianKummer.exists_pow_eq_of_isUnit R hn u.isUnit
  have hbu : IsUnit b := (isUnit_pow_iff hn0).mp (hbpow.symm ▸ u.isUnit)
  obtain ⟨v, hv⟩ := hbu
  refine ⟨v, Units.ext ?_⟩
  change (v : R) ^ n = (u : R)
  rw [hv]
  exact hbpow

/-- In the fraction field of a strictly Henselian DVR, every unit is an
nth power times an integral power of a chosen uniformizer, when n is a unit.
The ring-unit factor comes from the actual Hensel lifting theorem. -/
theorem fractionUnit_eq_pow_mul_uniformizer_zpow
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (n : ℕ) (hn : IsUnit (n : R)) {π : R} (hπ : Irreducible π) (x : Kˣ) :
    ∃ (y : Kˣ) (a : ℤ),
      (x : K) = (y : K) ^ n * (algebraMap R K π) ^ a := by
  obtain ⟨a, u, hx⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ x.ne_zero
  obtain ⟨v, hv⟩ := units_pow_surjective_of_isSepClosed R n hn u
  refine ⟨Units.map (algebraMap R K).toMonoidHom v, a, ?_⟩
  calc
    (x : K) = algebraMap R K (u : R) * (algebraMap R K π) ^ a := by
      simpa only [Units.smul_def, Algebra.smul_def] using hx
    _ = (algebraMap R K (v : R)) ^ n * (algebraMap R K π) ^ a := by
      rw [← map_pow]
      exact congrArg (fun z : R => algebraMap R K z * (algebraMap R K π) ^ a)
        (congrArg Units.val hv).symm
    _ = _ := rfl

end HenselianLocalRing

namespace IsDiscreteValuationRing

/-- A power of an actual DVR uniformizer can be the image of a ring unit
only for exponent zero, also for negative integral exponents. -/
theorem uniformizer_zpow_eq_mappedUnit_exponent_zero
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {π : R} (hπ : Irreducible π) (πK : Kˣ)
    (hπK : (πK : K) = algebraMap R K π)
    (a : ℤ) (u : Rˣ)
    (h : πK ^ a = Units.map (algebraMap R K).toMonoidHom u) : a = 0 := by
  have hNat (n : ℕ) (v : Rˣ)
      (hv : πK ^ n = Units.map (algebraMap R K).toMonoidHom v) : n = 0 := by
    have hR : π ^ n = (v : R) := by
      apply IsFractionRing.injective R K
      calc
        algebraMap R K (π ^ n) = (algebraMap R K π) ^ n :=
          map_pow (algebraMap R K) π n
        _ = (πK : K) ^ n := congrArg (fun z : K => z ^ n) hπK.symm
        _ = ((πK ^ n : Kˣ) : K) :=
          (map_pow (Units.coeHom K) πK n).symm
        _ = algebraMap R K (v : R) := congrArg Units.val hv
    have hp : IsUnit (π ^ n) := by
      rw [hR]
      exact v.isUnit
    exact (isUnit_pow_iff_of_not_isUnit hπ.not_isUnit).mp hp
  cases a with
  | ofNat n =>
    change πK ^ (n : ℤ) = Units.map (algebraMap R K).toMonoidHom u at h
    have hn : n = 0 := hNat n u (by simpa only [zpow_natCast] using h)
    rw [hn]
    rfl
  | negSucc n =>
    have hi := congrArg (fun z : Kˣ => z⁻¹) h
    change (πK ^ (-((n + 1 : ℕ) : ℤ)))⁻¹ =
      (Units.map (algebraMap R K).toMonoidHom u)⁻¹ at hi
    have he : πK ^ (n + 1) =
        Units.map (algebraMap R K).toMonoidHom (u⁻¹) := by
      simpa only [zpow_neg, zpow_natCast, inv_inv, map_inv] using hi
    exact False.elim (Nat.succ_ne_zero n (hNat (n + 1) (u⁻¹) he))

/-- The integral exponent in the DVR fraction-field unit/uniformizer
normal form is unique. -/
theorem uniformizer_zpow_eq_unit_mul_zpow_exponent
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {π : R} (hπ : Irreducible π) (πK : Kˣ)
    (hπK : (πK : K) = algebraMap R K π)
    (a b : ℤ) (u : Rˣ)
    (h : πK ^ a = Units.map (algebraMap R K).toMonoidHom u * πK ^ b) :
    a = b := by
  have he : πK ^ (a - b) = Units.map (algebraMap R K).toMonoidHom u := by
    rw [zpow_sub, h, mul_assoc, mul_inv_cancel, mul_one]
  exact sub_eq_zero.mp
    (uniformizer_zpow_eq_mappedUnit_exponent_zero R K hπ πK hπK (a - b) u he)

end IsDiscreteValuationRing
