/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGeneralFiber

/-! # Membership in a full fiber detects a noncritical configuration -/

public section

universe u

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {m : ℕ} {W : Divisor K F} {X : Fin 3 → Divisor K F} {P : Fin 3 → Place K F}

/-- Fullness detects whether the three main conormal equations are independent.
The auxiliary dimensions and the multiplier are the same in both directions. -/
theorem meetsFull_iff_not_critical_of_full_iff (hw : IsCanonicalClass W)
    (hg : 2 ≤ genusFF K F) (hm : m ≠ 0)
    (hf : ∀ A : Fin 3 → Divisor K F, ∀ C : Cells (3 * genusFF K F) → Divisor K F,
      Full m A C ↔ TransverseFiber m W A C)
    (hx : ∀ j, ReducedStar (X j)) (ha : AvoidsTheta m X) :
    MeetsFull (3 * genusFF K F) m X P ↔ ¬ IsCriticalCycle W X P := by
  constructor
  · rintro ⟨A, C, Z, h, hs, he⟩
    have ht := ((hf A C).mp h).2 P Z hs
    rw [← he]
    exact ht.2.1
  · intro hn
    obtain ⟨A, C, Z, ht, hs, he⟩ := exists_transverseFiber hw hg hm hx hn ha
    exact ⟨A, C, Z, (hf A C).mpr ht, hs, he⟩

end AlgebraicCurve.Divisor.ThetaCycle
