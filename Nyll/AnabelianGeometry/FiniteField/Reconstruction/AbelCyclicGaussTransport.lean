/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ReducedGaussMember
import Mathlib.Tactic.FinCases

/-! # The cyclic test on the images of three reduced Gauss flags -/

public section

namespace AlgebraicCurve.Divisor

universe u

variable {K F L : Type u} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
  {W T D E H X Y Z : Divisor K F} {P Q R : Place K F}

/-- The cyclic product of the three image members is detected by the
critical equation on the transported ordered triples. -/
theorem ReducedGaussMember.cyclicAt_domCongr_iff (e : Place K F ≃ Place K L)
    (he : ∀ A : Divisor K F, IsPrincipal (Finsupp.domCongr e A) ↔ A.IsPrincipal)
    (hw : IsCanonicalClass W)
    (hx : ReducedGaussMember W T D X) (hy : ReducedGaussMember W T E Y)
    (hz : ReducedGaussMember W T H Z)
    (hp : (H + T) P = 0) (hq : (H + T) Q = 0) (hr : (H + T) R = 0) :
    CyclicAt (Finsupp.domCongr e D) (Finsupp.domCongr e E) (Finsupp.domCongr e H)
        (e P) (e Q) (e R) ↔
      IsCriticalCycle (Finsupp.domCongr e W) (Finsupp.domCongr e ∘ ![X, Y, Z])
        (e ∘ ![P, Q, R]) := by
  have hd : Finsupp.domCongr e ∘ ![X, Y, Z] =
      ![Finsupp.domCongr e X, Finsupp.domCongr e Y, Finsupp.domCongr e Z] := by
    funext i
    fin_cases i <;> rfl
  have hv : e ∘ ![P, Q, R] = ![e P, e Q, e R] := by
    funext i
    fin_cases i <;> rfl
  rw [hd, hv]
  exact ReducedGaussMember.cyclicAt_iff ((isCanonicalClass_domCongr_iff e he P W).mpr hw)
    (hx.domCongr e he P hw) (hy.domCongr e he P hw) (hz.domCongr e he P hw)
    (add_apply_zero_domCongr e hp) (add_apply_zero_domCongr e hq) (add_apply_zero_domCongr e hr)

end AlgebraicCurve.Divisor
