/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Int.Interval
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Degree.FiniteSetOfDegEq
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic

/-! # Counting effective divisors by a marked multiplicity -/

@[expose] public section

namespace AlgebraicCurve

open Finset

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]

private theorem removeCopies {D : Divisor K F} (h : 0 ≤ D) (v : Place K F)
    {m n : ℕ} (hm : (m : ℤ) ≤ D v) (hn : Divisor.degree D = n) :
    0 ≤ D - Finsupp.single v (m : ℤ) ∧ m * v.deg ≤ n ∧
      Divisor.degree (D - Finsupp.single v (m : ℤ)) = ((n - m * v.deg : ℕ) : ℤ) := by
  classical
  have effective : 0 ≤ D - Finsupp.single v (m : ℤ) := by
    apply sub_nonneg.mpr
    refine Finsupp.le_def.mpr fun w => ?_
    by_cases e : v = w
    · subst w
      rwa [Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne (Ne.symm e)]
    exact Finsupp.le_def.mp h w
  have bound := Divisor.degree_nonneg_of_nonneg (D := D - Finsupp.single v (m : ℤ)) effective
  rw [map_sub, hn, Divisor.degree_single, sub_nonneg] at bound
  have le : m * v.deg ≤ n := by exact_mod_cast bound
  refine ⟨effective, le, ?_⟩
  rw [map_sub, hn, Divisor.degree_single, Nat.cast_sub le, Nat.cast_mul]


private theorem positiveWeight (v : Place K F) : 0 < v.deg := by
  have : Module.Finite K v.ResidueField := IsCurveOver.finiteResidue v
  exact Module.finrank_pos (R := K) (M := v.ResidueField)

end

variable {K F : Type*} [Field K] [Finite K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- Remove one place from a nonzero effective divisor, then recur at smaller degree. -/
theorem finite_effective_divisors (m : ℕ) :
    {D : Divisor K F | 0 ≤ D ∧ Divisor.degree D = (m : ℤ)}.Finite := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have cover := Set.Finite.biUnion (Icc 1 m).finite_toSet fun d hd =>
      Set.Finite.biUnion (Place.finite_setOf_deg_eq K F d) fun v _ =>
        (ih (m - d) (by
          obtain ⟨pos, le⟩ := mem_Icc.mp (show d ∈ Icc 1 m from hd)
          omega)).image (fun E => E + Finsupp.single v (1 : ℤ))
    refine (cover.insert 0).subset ?_
    rintro D ⟨h, hn⟩
    by_cases z : D = 0
    · exact Or.inl z
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr z
    have pos : 0 < D v :=
      lt_of_le_of_ne (Finsupp.le_def.mp h v) (Finsupp.mem_support_iff.mp hv).symm
    obtain ⟨eff, le, deg⟩ := removeCopies h v (m := 1) (by omega) hn
    simp only [Nat.cast_one, one_mul] at eff le deg
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨v.deg, mem_Icc.mpr ⟨positiveWeight v, le⟩,
      Set.mem_iUnion₂.mpr ⟨v, rfl, _, ⟨eff, deg⟩, sub_add_cancel _ _⟩⟩)

/-- Mark a positive multiplicity at one place. Its weight is the degree of the place.
Removing all marked copies gives a residual divisor and a divisor of the removed degree. -/
theorem card_effectiveDivisors_mul_eq_sum
    (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [AlgebraicCurve.IsCurveOver k F] [Algebra.EssFiniteType k F] (n : ℕ) :
    n * Nat.card {D : AlgebraicCurve.Divisor k F //
        0 ≤ D ∧ AlgebraicCurve.Divisor.degree D = (n : ℤ)} =
      ∑ r ∈ Finset.Icc 1 n,
        (∑ d ∈ Nat.divisors r, d * Nat.card {v : AlgebraicCurve.Place k F | v.deg = d}) *
          Nat.card {D : AlgebraicCurve.Divisor k F //
            0 ≤ D ∧ AlgebraicCurve.Divisor.degree D = ((n - r : ℕ) : ℤ)} := by
  classical
  let E := fun i => (finite_effective_divisors (K := k) (F := F) i).toFinset
  let P := fun i => (Place.finite_setOf_deg_eq k F i).toFinset
  let marks := (E n).sigma fun D => D.support.sigma fun v => Icc 1 (D v).toNat
  let pieces := (Icc 1 n).sigma fun r => r.divisors.sigma fun d =>
    (P d).sigma fun _ => E (n - r)
  calc
    _ = ∑ t ∈ marks, t.2.1.deg := by
      simp only [marks, sum_sigma, sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      erw [Nat.card_eq_card_finite_toFinset (finite_effective_divisors (K := k) (F := F) n),
        mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun D hD => ?_
      obtain ⟨h, deg⟩ := (Set.Finite.mem_toFinset _).mp hD
      apply Int.ofNat_inj.mp
      rw [← deg, Divisor.degree_sum, Nat.cast_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [Nat.cast_mul, Int.toNat_of_nonneg (Finsupp.le_def.mp h v)]
    _ = ∑ t ∈ pieces, t.2.1 := by
      refine sum_bij'
        (fun ⟨D, v, m⟩ _ => ⟨m * v.deg, v.deg, v, D - Finsupp.single v (m : ℤ)⟩)
        (fun ⟨r, d, v, R⟩ _ => ⟨R + Finsupp.single v ((r / d : ℕ) : ℤ), v, r / d⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨D, v, m⟩ h
        simp only [marks, pieces, E, P, mem_sigma, mem_Icc, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, Nat.mem_divisors] at h ⊢
        obtain ⟨⟨hD, deg⟩, _, hm, le⟩ := h
        obtain ⟨eff, bound, degree⟩ := removeCopies hD v (m := m) (by omega) deg
        have pos := Nat.mul_pos hm (positiveWeight v)
        exact ⟨⟨pos, bound⟩, ⟨dvd_mul_left _ _, pos.ne'⟩, trivial, eff, degree⟩
      · rintro ⟨r, d, v, R⟩ h
        simp only [marks, pieces, E, P, mem_sigma, mem_Icc, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, Nat.mem_divisors, Finsupp.mem_support_iff] at h ⊢
        obtain ⟨⟨hr, bound⟩, ⟨hd, _⟩, rfl, eff, deg⟩ := h
        have prod := Nat.div_mul_cancel hd
        have pos : 0 < r / v.deg := Nat.pos_of_ne_zero fun e => by
          rw [e, zero_mul] at prod
          omega
        refine ⟨⟨add_nonneg eff (Finsupp.single_nonneg.mpr (by positivity)), ?_⟩, ?_⟩
        · rw [map_add, Divisor.degree_single, deg, ← Nat.cast_mul, prod,
            Nat.cast_sub bound, sub_add_cancel]
        have nn : 0 ≤ R v := Finsupp.le_def.mp eff v
        rw [add_apply, Finsupp.single_eq_same]
        omega
      · rintro ⟨D, v, m⟩ _
        simp only [Nat.mul_div_cancel _ (positiveWeight v), sub_add_cancel]
      · rintro ⟨r, d, v, R⟩ h
        simp only [pieces, P, mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          Nat.mem_divisors] at h
        obtain ⟨_, ⟨hd, _⟩, rfl, _⟩ := h
        simp only [Nat.div_mul_cancel hd, add_sub_cancel_right]
      · rintro ⟨D, v, m⟩ _
        rfl
    _ = _ := by
      simp only [pieces, E, P, sum_sigma, sum_const, smul_eq_mul,
        sum_mul]
      refine sum_congr rfl fun r _ => sum_congr rfl fun d _ => ?_
      erw [Nat.card_eq_card_finite_toFinset (Place.finite_setOf_deg_eq k F d),
        Nat.card_eq_card_finite_toFinset (finite_effective_divisors (K := k) (F := F) (n - r))]
      rw [card_sigma, sum_const, smul_eq_mul]
      ring

end AlgebraicCurve
