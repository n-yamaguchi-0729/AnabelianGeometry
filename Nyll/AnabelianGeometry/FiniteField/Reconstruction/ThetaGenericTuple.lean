/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTupleFilter
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaReducedTuple
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelOpenSums
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaMovingPoint

/-! # Generic independent point conditions for ordered Abel sums -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Constructible Filter

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- Ordered tuples of generically chosen points have no repetitions. -/
theorem eventually_tuple_injective {X : Type*} (n : ℕ) :
    ∀ᶠ t : Fin n → X in tupleCofinite n, Function.Injective t := by
  induction n with
  | zero =>
    rw [eventually_tuple_zero]
    exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [eventually_tuple_succ]
    apply Eventually.of_forall
    intro P
    have hu : ∀ᶠ t : Fin n → X in tupleCofinite n, ∀ i, t i ≠ P :=
      eventually_all.mpr fun i => eventually_tuple_coord i (eventually_cofinite_ne P)
    filter_upwards [hu, ih] with t ht hi
    exact Fin.cons_injective_of_injective (fun ⟨i, h⟩ => ht i h) hi

/-- Divisor addition in the order used by the iterated cofinite filter. -/
theorem tupleDivisor_cons {n : ℕ} (P : Place K F) (t : Fin n → Place K F) :
    tupleDivisor (Fin.cons P t) = pt[P] + tupleDivisor t := by
  simp only [tupleDivisor, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

variable [IsAlgClosed K] [IsCurveOver K F]

/-- Generic points cut down the dimension one at a time, until no
nonzero section remains. -/
theorem eventually_ell_sub_tuple (p : Place K F) (D : Divisor K F)
    (n : ℕ) (hn : n ≤ ell D) :
    ∀ᶠ t in tupleCofinite n, ell (D - tupleDivisor t) = ell D - n := by
  induction n generalizing D with
  | zero =>
    rw [eventually_tuple_zero, tupleDivisor, Fin.sum_univ_zero, sub_zero, Nat.sub_zero]
  | succ n ih =>
    obtain ⟨E, he⟩ := (ell_pos_iff_completeLinearSystem_nonempty p D).mp (by omega)
    rw [eventually_tuple_succ]
    filter_upwards [E.support.eventually_cofinite_notMem] with Q hQ
    have h₁ := ell_sub_point_lt_of_avoids Q he (Finsupp.notMem_support_iff.mp hQ)
    have h₂ := ell_le_ell_sub_single_add_deg D Q
    rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at h₂
    filter_upwards [ih (D - pt[Q]) (by omega)] with t ht
    rw [tupleDivisor_cons, ← sub_sub, ht]
    omega

variable [Algebra.EssFiniteType K F]

/-- A general tuple of at most g points has a unique effective divisor in
its class. This also applies to g minus two points defining a canonical pencil. -/
theorem eventually_ell_tuple_eq_one (p : Place K F) (n : ℕ) (hn : n ≤ genusFF K F) :
    ∀ᶠ t : Fin n → Place K F in tupleCofinite n, ell (tupleDivisor t) = 1 := by
  obtain ⟨W, hw⟩ := exists_isCanonicalClass p
  filter_upwards [eventually_ell_sub_tuple p W n (hn.trans_eq hw.2.symm)] with t ht
  have hr := hw.riemannRoch p (tupleDivisor t)
  rw [ht, hw.2, show degree (tupleDivisor t) = n from degree_sum_geometric_points t] at hr
  omega

/-- General ordered tuples of g minus one points represent reduced regular
theta classes. -/
theorem eventually_reducedStar_tuple (p : Place K F) (hg : 1 ≤ genusFF K F) :
    ∀ᶠ t : Fin (genusFF K F - 1) → Place K F in tupleCofinite (genusFF K F - 1),
      ReducedStar (tupleDivisor t) := by
  filter_upwards [eventually_ell_tuple_eq_one p _ (Nat.sub_le _ 1),
    eventually_tuple_injective _] with t ht hi
  have hx : IsThetaStar (tupleDivisor t) := by
    refine ⟨?_, ht⟩
    rw [show degree (tupleDivisor t) = (↑(genusFF K F - 1 : ℕ) : ℤ) from
      degree_sum_geometric_points t]
    omega
  exact (reducedStar_iff_coeff_le_one hx
    (mem_own_completeLinearSystem (tupleDivisor_nonneg t))).mpr
      ((tupleDivisor_le_one_iff t).mpr hi)

end AlgebraicCurve.Divisor.ThetaCycle
