/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.JacobianVarieties.Pic0.NsmulEqJacobianPack
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.IntermediateField
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions

/-! # Divisibility of Picard classes over finite extensions of a rational function field -/

@[expose] public section

universe u v

namespace AlgebraicCurve.Pic0

private theorem signedDivision {K A : Type*} [Field K] [AddCommGroup A]
    (divide : ∀ n : ℕ, n ≠ 0 → (n : K) ≠ 0 → ∀ a : A, ∃ b : A, n • b = a)
    (m : ℤ) (hm : (m : K) ≠ 0) (a : A) : ∃ b : A, m • b = a := by
  have nonzero : (m.natAbs : K) ≠ 0 := by
    intro h
    apply hm
    rcases Int.natAbs_eq m with pos | neg
    · rw [pos, Int.cast_natCast, h]
    · rw [neg, Int.cast_neg, Int.cast_natCast, h, neg_zero]
  obtain ⟨b, hb⟩ := divide m.natAbs (fun eq => nonzero (by rw [eq, Nat.cast_zero])) nonzero a
  rcases Int.natAbs_eq m with pos | neg
  · exact ⟨b, by rw [pos, natCast_zsmul, hb]⟩
  · exact ⟨-b, by rw [neg, neg_zsmul, smul_neg, neg_neg, natCast_zsmul, hb]⟩

theorem exists_zsmul_eq_of_finiteDimensional_ratFunc
    (K : Type u) [Field K] [IsAlgClosed K]
    (L' : Type v) [Field L'] [Algebra K L'] [Algebra (RatFunc K) L']
    [IsScalarTower K (RatFunc K) L'] [FiniteDimensional (RatFunc K) L'] :
    ∀ m : ℤ, (m : K) ≠ 0 → ∀ x : Pic0 K L', ∃ y : Pic0 K L', m • y = x := by
  let x := algebraMap (RatFunc K) L' RatFunc.X
  have transcendental : Transcendental K x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc K) L').injective).mpr
      RatFunc.transcendental_X
  have finite : FiniteDimensional (IntermediateField.adjoin K ({x} : Set L')) L' := by
    apply finiteDimensional_adjoin_algebraMap (L := K) (F' := L') (RatFunc.X : RatFunc K)
    rw [RatFunc.adjoin_X]
    exact FiniteDimensional.of_finrank_pos
      (by rw [IntermediateField.finrank_top]; exact Nat.one_pos)
  obtain ⟨t, ht, degree, separable⟩ :=
    exists_separating_transcendental_of_perfectField (K := K) transcendental finite
  let : IsCurveOver K L' := isCurveOver_of_transcendental (x := t) ht degree separable
  obtain ⟨M⟩ := CurveModel.nonempty_of_perfectField K L' ⟨t, ht, degree⟩
  obtain ⟨v⟩ := M.nonempty_place
  exact signedDivision (K := K) fun n _ h => divideOnModel M (M.pointEquivPlace.symm v) n
    (isUnit_iff_ne_zero.mpr h)

end AlgebraicCurve.Pic0
