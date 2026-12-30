/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralAlgClosed
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFinitePower

/-! # Smooth proper integral powers over an algebraically closed field -/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SchemePower

universe u

variable {K : Type u} [Field K] [IsAlgClosed K] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of K)) [IsProper c] [IsIntegral C] (d : ℕ)
  [SmoothOfRelativeDimension d c]

private theorem exists_fin_power (n : ℕ) :
    ∃ X : SchemePower c (Fin n), IsProper X.base ∧ IsIntegral X.obj ∧
      SmoothOfRelativeDimension (n * d) X.base := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact ⟨emptyPower c, inferInstanceAs (IsProper (𝟙 (Spec (.of K)))),
      inferInstanceAs (IsIntegral (Spec (.of K))),
      inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (.of K))))⟩
  | succ n ih =>
    obtain ⟨X, hX, hi, hs⟩ := ih
    have : Smooth c := SmoothOfRelativeDimension.smooth d c
    have : GeometricallyIntegral c := geometricallyIntegral_of_isAlgClosed c
    have : IsLocallyNoetherian X.obj := LocallyOfFiniteType.isLocallyNoetherian X.base
    rw [Nat.succ_mul, Nat.add_comm (n * d) d]
    exact ⟨X.succPower, inferInstanceAs (IsProper (pullback.snd c X.base ≫ X.base)),
      inferInstanceAs (IsIntegral (pullback c X.base)),
      inferInstanceAs (SmoothOfRelativeDimension (d + n * d) (pullback.snd c X.base ≫ X.base))⟩

/-- The dimension of a finite power is multiplied by the number of factors,
also for the empty power. -/
theorem exists_smooth_proper (I : Type*) [Fintype I] :
    ∃ X : SchemePower c I, IsProper X.base ∧ IsIntegral X.obj ∧
      SmoothOfRelativeDimension (Fintype.card I * d) X.base := by
  obtain ⟨X, hp, hi, hs⟩ := exists_fin_power c d (Fintype.card I)
  exact ⟨X.reindex (Fintype.equivFin I), hp, hi, hs⟩

end AlgebraicGeometry.SchemePower
