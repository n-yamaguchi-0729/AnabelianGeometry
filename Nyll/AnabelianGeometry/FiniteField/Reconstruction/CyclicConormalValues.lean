/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalCycle
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.CyclicPencilValues
import Mathlib.Tactic.FinCases

/-! # Cyclic products as a critical equation of three Gauss lines -/

public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- On a pencil with a common fixed divisor the vanishing of the cyclic
conormal determinant is the intrinsic relation on the three members. -/
theorem isCriticalCycle_iff_cyclicAt {W X Y Z D E H T : Divisor K F}
    {P Q R : Place K F} {α β γ : LSpace W} (hw : IsCanonicalClass W)
    (hx : IsThetaStar X) (hy : IsThetaStar Y) (hz : IsThetaStar Z)
    (hα : IsGaussSection X α) (hβ : IsGaussSection Y β) (hγ : IsGaussSection Z γ)
    (hd : D + T = divOf α.val + W) (he : E + T = divOf β.val + W)
    (hh : H + T = divOf γ.val + W)
    (hcP : evalAtPoint W P γ ≠ 0) (hcQ : evalAtPoint W Q γ ≠ 0)
    (hcR : evalAtPoint W R γ ≠ 0) :
    IsCriticalCycle W ![X, Y, Z] ![P, Q, R] ↔ CyclicAt D E H P Q R := by
  have ht : ∀ i, IsThetaStar (![X, Y, Z] i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have hg : ∀ i, IsGaussSection (![X, Y, Z] i) (![α, β, γ] i) := by
    intro i
    fin_cases i
    · exact hα
    · exact hβ
    · exact hγ
  rw [isCriticalCycle_iff hw ht hg, cyclicConormal_det, sub_eq_zero]
  exact (cyclicAt_iff_evalAtPoint hα.1 hβ.1 hγ.1 hd he hh hcP hcQ hcR).symm

end AlgebraicCurve.Divisor
