/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.Ring

/-!
# A generically separable equation for an integral element

Over the fraction field, replace the equation by a squarefree polynomial.
Clearing denominators in that polynomial and in a Bézout identity for
its derivative produces one nonzero exceptional coefficient. Monicity
of the original equation lets us descend divisibility to the base ring.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem clear_denominators (p : (FractionRing R)[X]) :
    ∃ (q : R[X]) (a : R), a ≠ 0 ∧
      q.map (algebraMap R (FractionRing R)) = C (algebraMap R (FractionRing R) a) * p := by
  obtain ⟨a, ha, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at he
  exact ⟨_, a, mem_nonZeroDivisors_iff_ne_zero.mp ha, he⟩

/-- Clear the denominators in the Bézout identity expressing generic
separability. The constant on the right may vanish at a special fiber. -/
theorem exists_bezout_of_separable {q : R[X]}
    (hs : (q.map (algebraMap R (FractionRing R))).Separable) :
    ∃ (u v : R[X]) (a : R), a ≠ 0 ∧ u * q + v * derivative q = C a := by
  obtain ⟨f, g, h⟩ := (separable_def' _).mp hs
  obtain ⟨u, a, ha, hu⟩ := clear_denominators f
  obtain ⟨v, b, hb, hv⟩ := clear_denominators g
  refine ⟨C b * u, C a * v, a * b, mul_ne_zero ha hb, ?_⟩
  let i := algebraMap R (FractionRing R)
  apply Polynomial.map_injective i (IsFractionRing.injective _ _)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, map_C, map_C, map_C, hu, hv, ← derivative_map, map_mul, map_mul]
  calc
    _ = C (i a) * C (i b) * (f * q.map i + g * derivative (q.map i)) := by ring
    _ = _ := by rw [h, mul_one]

/-- A monic equation in characteristic zero divides a power of a
generically separable equation, with an explicit Bézout identity over
the original domain. -/
theorem exists_generically_separable_equation [CharZero R] {p : R[X]} (hp : p.Monic) :
    ∃ (q : R[X]) (n : ℕ), p ∣ q ^ n ∧
      ∃ (u v : R[X]) (a : R), a ≠ 0 ∧ u * q + v * derivative q = C a := by
  let i := algebraMap R (FractionRing R)
  obtain ⟨f, n, hf, _, hd⟩ := exists_squarefree_dvd_pow_of_ne_zero (hp.map i).ne_zero
  obtain ⟨q, a, ha, hq⟩ := clear_denominators f
  have hs : (q.map i).Separable := by
    rw [hq]
    have hn : i a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha
    exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hn))
      (PerfectField.separable_iff_squarefree.mpr hf)
  refine ⟨q, n, ?_, exists_bezout_of_separable hs⟩
  rw [← Polynomial.map_dvd_map i (IsFractionRing.injective _ _) hp,
    Polynomial.map_pow, hq, mul_pow]
  exact dvd_mul_of_dvd_right hd _

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
