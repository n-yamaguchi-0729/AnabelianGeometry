/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCycleSupport

/-! # Transport of the divisor coordinates of a cyclic theta fiber -/

@[expose] public noncomputable section

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
  (e : Place K F ≃ Place K L) {n : ℕ}

/-- Apply the point bijection to each member of an indexed tuple. -/
def pointTuple (I : Type*) : (I → Place K F) ≃ (I → Place K L) :=
  Equiv.piCongrRight fun _ => e

/-- Apply the induced divisor map to each member of an indexed tuple. -/
def divisorTuple (I : Type*) : (I → Divisor K F) ≃ (I → Divisor K L) :=
  Equiv.piCongrRight fun _ => (Finsupp.domCongr e).toEquiv

theorem pointTuple_apply {I : Type*} (x : I → Place K F) (i : I) :
    pointTuple e I x i = e (x i) := rfl

theorem divisorTuple_apply {I : Type*} (D : I → Divisor K F) (i : I) :
    divisorTuple e I D i = Finsupp.domCongr e (D i) := rfl

theorem auxiliarySum_domCongr (Z : Cells n → Place K F) (j : Fin 3) :
    auxiliarySum (pointTuple e _ Z) j = Finsupp.domCongr e (auxiliarySum Z j) := by
  simp only [auxiliarySum, pointTuple_apply, map_sum, domCongr_single_place]

theorem mainClass_domCongr (m : ℕ) (A : Fin 3 → Divisor K F)
    (P : Fin 3 → Place K F) (Z : Cells n → Place K F) :
    mainClass m (divisorTuple e _ A) (pointTuple e _ P) (pointTuple e _ Z) =
      divisorTuple e _ (mainClass m A P Z) := by
  funext j
  simp only [mainClass, pointTuple_apply, divisorTuple_apply, auxiliarySum_domCongr,
    map_sub, map_add, map_nsmul, domCongr_single_place]

theorem cellClass_domCongr (C : Cells n → Divisor K F)
    (P : Fin 3 → Place K F) (Z : Cells n → Place K F) :
    cellClass (divisorTuple e _ C) (pointTuple e _ P) (pointTuple e _ Z) =
      divisorTuple e _ (cellClass C P Z) := by
  funext i
  simp only [cellClass, pointTuple_apply, divisorTuple_apply, map_sub, domCongr_single_place]

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K L]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K L]
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)

include he

theorem onTheta_domCongr_iff (p : Place K F) (D : Divisor K F) :
    OnTheta (Finsupp.domCongr e D) ↔ OnTheta D := by
  unfold OnTheta
  rw [degree_domCongr, ell_domCongr e he p, ← genusFF_eq_of_principal e he p]

/-- The unique effective representative is reduced precisely when its
transport is reduced. -/
theorem reducedStar_domCongr_iff (p : Place K F) (D : Divisor K F) :
    ReducedStar (Finsupp.domCongr e D) ↔ ReducedStar D := by
  unfold ReducedStar
  rw [isThetaStar_domCongr_iff e he p]
  refine and_congr_right fun _ => Iff.symm (e.forall_congr fun v => ?_)
  rw [← domCongr_single_place e, ← map_nsmul, ← map_sub, ell_domCongr e he p]

end AlgebraicCurve.Divisor.ThetaCycle
