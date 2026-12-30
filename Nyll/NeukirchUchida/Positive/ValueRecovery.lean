/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.KummerMap.UnitClasses
public import Nyll.NeukirchUchida.Horizontal.ValueBasis
public import Nyll.NeukirchUchida.Positive.PowerSeparation
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Valuation.Algebraic

/-! # Detecting actual units over finite levels of a purely inseparable extension -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal KummerMap Module

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    {p d : ℕ} (U : ValuationSubring F)

local notation "V" => U.comap (algebraMap K F)

private theorem coordinate_dvd (B : ValueBasis V d) {a b : Kˣ} {j k n : ℕ}
    (hn : p.Coprime n) (h : U.valuation (algebraMap K F a) ^ p ^ j =
      U.valuation (algebraMap K F b) ^ (n * k)) (i : Fin d) :
    n ∣ (B.value (Additive.ofMul a) i).natAbs := by
  have hu : a ^ p ^ j / b ^ (n * k) ∈ (V).unitGroup := by
    rw [(V).mem_unitGroup_iff]
    apply (U.valuation_comap_isEquiv (algebraMap K F)).eq_one_iff_eq_one.mp
    change U.valuation (algebraMap K F (↑(a ^ p ^ j / b ^ (n * k)) : K)) = 1
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      map_div₀, map_pow, map_pow, map_div₀, map_pow, map_pow, h]
    exact div_self (pow_ne_zero _ (U.valuation.ne_zero_iff.mpr
      ((map_ne_zero _).mpr b.ne_zero)))
  have hv := (B.zero_iff _).mpr hu
  simp only [ofMul_div, ofMul_pow, map_sub, map_nsmul, sub_eq_zero] at hv
  have he := congrFun hv i
  simp only [Pi.smul_apply, nsmul_eq_mul] at he
  apply (hn.symm.pow_right j).dvd_of_dvd_mul_left
  rw [← Int.natAbs_natCast (p ^ j), ← Int.natAbs_mul, he, Int.natAbs_mul,
    Int.natAbs_natCast]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

variable [hp : Fact p.Prime] [CharP K p]
    (P : Type*) [Field P] [Algebra K P] [Algebra P F] [IsScalarTower K P F]
    [IsPurelyInseparable K P] [FiniteDimensional P F]

local notation "N" => Nat.factorial (finrank P F)

private theorem power_value_in_base (x : Fˣ) :
    ∃ (m : ℕ) (a : Kˣ),
      U.valuation (algebraMap K F a) = (U.valuation x ^ N) ^ p ^ m := by
  obtain ⟨n, z, hn, hle, hz⟩ :=
    U.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := P) (x : F))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hn (hle.trans (minpoly.natDegree_le _))
  obtain ⟨m, a, ha⟩ := IsPurelyInseparable.pow_mem K p (z ^ k)
  have he : U.valuation (algebraMap K F a) = (U.valuation x ^ N) ^ p ^ m := by
    rw [IsScalarTower.algebraMap_apply K P F, ha, map_pow, map_pow, map_pow, map_pow,
      hk, pow_mul, hz]
  have ha₀ : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at he
    exact pow_ne_zero _ (pow_ne_zero _ (U.valuation.ne_zero_iff.mpr x.ne_zero)) he.symm
  exact ⟨m, Units.mk0 a ha₀, he⟩

include P in
/-- Over a finite extension of a purely inseparable tower the prime-to-characteristic
classes detect actual valuation units whenever the original value group has an
integral basis. This also applies to nondiscrete perfections of divisorial valuations. -/
theorem unit_iff_coprime_unitClasses (B : ValueBasis V d) (x : Fˣ) :
    x ∈ U.unitGroup ↔ ∀ n : ℕ, p.Coprime n → classOf n x ∈ unitClasses U n := by
  refine ⟨fun hx _ _ ↦ ⟨x, hx, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨m, a, ha⟩ := power_value_in_base (K := K) (p := p) U P x
  have hu : a ∈ (V).unitGroup := by
    apply (B.zero_iff a).mp
    funext i
    apply Int.natAbs_eq_zero.mp
    apply eq_zero_of_coprime_dvd (p := p)
    intro n hn
    obtain ⟨y, hy⟩ := (classOf_mem_unitClasses_iff U n x).mp (h n hn)
    rw [U.mem_unitGroup_iff, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (U.valuation.ne_zero_iff.mpr
        y.ne_zero))] at hy
    obtain ⟨j, b, hb⟩ := power_value_in_base (K := K) (p := p) U P y
    refine coordinate_dvd U B (a := a) (b := b) (j := j) (k := p ^ m) hn ?_ i
    rw [ha, hb, hy, pow_mul, pow_right_comm (U.valuation y) n N,
      pow_right_comm (U.valuation y ^ N) n (p ^ m),
      pow_right_comm ((U.valuation y ^ N) ^ p ^ m) n (p ^ j),
      pow_right_comm (U.valuation y ^ N) (p ^ m) (p ^ j),
      pow_right_comm ((U.valuation y ^ N) ^ p ^ j) (p ^ m) n]
  have h₁ := (U.valuation_comap_isEquiv (algebraMap K F)).eq_one_iff_eq_one.mpr
    (((V).mem_unitGroup_iff a).mp hu)
  change U.valuation (algebraMap K F a) = 1 at h₁
  rw [ha, pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero m hp.out.ne_zero),
    pow_eq_one_iff_of_nonneg zero_le (Nat.factorial_pos _).ne'] at h₁
  exact (U.mem_unitGroup_iff x).mpr h₁

end Nyll.NeukirchUchida.Positive
