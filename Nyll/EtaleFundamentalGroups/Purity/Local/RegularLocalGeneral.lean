/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.RingTheory.RegularLocalRing.MaximalCohenMacaulay

/-!
# Regular hypersurface sections of regular local domains

The dimension induction in local purity chooses a parameter with a nonzero
cotangent class. The regular quotient theorem in Stacks gives regularity and
the drop by one in Krull dimension for the principal quotient.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open IsLocalRing

universe u

/-- A positive-dimensional regular local domain contains a parameter whose
principal quotient is again regular local.  The parameter and its
transversality to the square of the maximal ideal are produced internally
from a nonzero cotangent vector. -/
theorem exists_parameter_with_regularLocalRing_quotient
    {R : Type u} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (hdim : (1 : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ x : R, x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 ∧
      IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)) := by
  let m : Ideal R := maximalIdeal R
  have hfin :
      0 < Module.finrank (ResidueField R) (CotangentSpace R) := by
    have hreg :=
      (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp
        (inferInstance : IsRegularLocalRing R)
    rw [← hreg] at hdim
    exact_mod_cast hdim
  obtain ⟨z, hz⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp hfin
  obtain ⟨x', hx'⟩ := m.toCotangent_surjective z
  let x : R := x'
  have hxMem : x ∈ maximalIdeal R := x'.property
  have hxSq : x ∉ maximalIdeal R ^ 2 := by
    intro hxSquare
    apply hz
    rw [← hx']
    exact (m.toCotangent_eq_zero x').mpr (by
      simpa only [m, x] using hxSquare)
  exact ⟨x, hxMem, hxSq,
    (quotient_isRegularLocalRing R x hxMem hxSq).1⟩

/-- Cutting a regular local domain of dimension `n + 1` by the parameter
constructed above gives a regular local ring of dimension exactly `n`.
This is the dimension-decreasing datum used by induction in local purity. -/
theorem exists_parameter_with_regularLocalRing_quotient_ringKrullDim_eq
    {R : Type u} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (n : ℕ)
    (hdim : ringKrullDim R = ((n + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ x : R, x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 ∧
      IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)) ∧
      ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) =
        (n : WithBot ℕ∞) := by
  have hpositive : (1 : WithBot ℕ∞) ≤ ringKrullDim R := by
    rw [hdim]
    exact_mod_cast Nat.le_add_left 1 n
  obtain ⟨x, hxMem, hxSq, hregularQuotient⟩ :=
    exists_parameter_with_regularLocalRing_quotient hpositive
  have hdimSucc := (quotient_isRegularLocalRing R x hxMem hxSq).2
  have hdimQuotient :
      ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) =
        (n : WithBot ℕ∞) := by
    apply ENat.WithBot.add_one_cancel.mp
    calc
      ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) + 1 =
          ringKrullDim R := hdimSucc
      _ = ((n + 1 : ℕ) : WithBot ℕ∞) := hdim
      _ = (n : WithBot ℕ∞) + 1 := by norm_num
  exact ⟨x, hxMem, hxSq, hregularQuotient, hdimQuotient⟩

/-- In dimension at least three, one can choose the regular parameter so that
the regular local quotient still has dimension at least two.  This is the
purely algebraic induction step preceding the local extension theorem. -/
theorem exists_parameter_with_regularLocalRing_quotient_of_three_le_ringKrullDim
    {R : Type u} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (hdim : (3 : WithBot ℕ∞) ≤ ringKrullDim R) :
    ∃ x : R, x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 ∧
      IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)) ∧
      (2 : WithBot ℕ∞) ≤
        ringKrullDim (R ⧸ Ideal.span ({x} : Set R)) := by
  let d : ℕ := (maximalIdeal R).spanFinrank
  have hregularDimension : (d : WithBot ℕ∞) = ringKrullDim R := by
    exact IsRegularLocalRing.spanFinrank_maximalIdeal
  have hthree : 3 ≤ d := by
    rw [← hregularDimension] at hdim
    exact_mod_cast hdim
  let n : ℕ := d - 1
  have hd : d = n + 1 := by
    dsimp only [n]
    omega
  have hdimSuccessor :
      ringKrullDim R = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [← hregularDimension, hd]
  obtain ⟨x, hxMem, hxSq, hregularQuotient, hdimQuotient⟩ :=
    exists_parameter_with_regularLocalRing_quotient_ringKrullDim_eq
      n hdimSuccessor
  have hn : 2 ≤ n := by
    dsimp only [n]
    omega
  refine ⟨x, hxMem, hxSq, hregularQuotient, ?_⟩
  rw [hdimQuotient]
  exact_mod_cast hn

end EtaleFundamentalGroups

end
