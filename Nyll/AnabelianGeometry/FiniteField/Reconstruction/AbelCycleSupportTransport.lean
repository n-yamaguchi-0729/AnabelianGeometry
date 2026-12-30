/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCycleTransport

/-! # Bijections of cyclic fiber supports preserve admissibility -/

@[expose] public noncomputable section

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
  (e : Place K F ≃ Place K L) {n : ℕ}

/-- Transport all main and auxiliary points simultaneously. -/
def supportTuple (n : ℕ) :
    ((Fin 3 → Place K F) × (Cells n → Place K F)) ≃
      ((Fin 3 → Place K L) × (Cells n → Place K L)) :=
  (pointTuple e _).prodCongr (pointTuple e _)

variable [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K L]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K L]
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
  (p : Place K F) (m : ℕ) (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F)

include he p

theorem mem_support_domCongr_iff (z : (Fin 3 → Place K F) × (Cells n → Place K F)) :
    supportTuple e n z ∈ support m (divisorTuple e _ A) (divisorTuple e _ C) ↔
      z ∈ support m A C := by
  rcases z with ⟨P, Z⟩
  change (pointTuple e _ P, pointTuple e _ Z) ∈ support m _ _ ↔ _
  simp only [support, Set.mem_ofPred_eq, mainClass_domCongr, cellClass_domCongr,
    divisorTuple_apply, onTheta_domCongr_iff e he p]

/-- There is a bijection on supports with no finiteness requirement. -/
theorem support_bijOn :
    Set.BijOn (supportTuple e n) (support m A C)
      (support m (divisorTuple e _ A) (divisorTuple e _ C)) := by
  refine ⟨fun z hz => (mem_support_domCongr_iff e he p m A C z).mpr hz,
    (supportTuple e n).injective.injOn, ?_⟩
  intro y hy
  obtain ⟨z, rfl⟩ := (supportTuple e n).surjective y
  exact ⟨z, (mem_support_domCongr_iff e he p m A C z).mp hy, rfl⟩

theorem support_ncard_domCongr :
    (support m (divisorTuple e _ A) (divisorTuple e _ C)).ncard =
      (support m A C).ncard :=
  (support_bijOn e he p m A C).ncard_eq.symm

theorem admissible_domCongr_iff :
    Admissible m (divisorTuple e _ A) (divisorTuple e _ C) ↔ Admissible m A C := by
  unfold Admissible
  rw [← (support_bijOn e he p m A C).finite_iff_finite]
  refine and_congr_right fun _ => Iff.symm ((supportTuple e n).forall_congr fun z => ?_)
  rw [mem_support_domCongr_iff e he p]
  apply imp_congr_right
  intro _
  rcases z with ⟨P, Z⟩
  simp only [supportTuple, Equiv.prodCongr_apply, Prod.map_apply',
    mainClass_domCongr, cellClass_domCongr,
    divisorTuple_apply, reducedStar_domCongr_iff e he p]

end AlgebraicCurve.Divisor.ThetaCycle
