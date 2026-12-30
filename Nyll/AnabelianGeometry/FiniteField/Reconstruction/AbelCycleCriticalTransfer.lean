/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCycleFullTransport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMeetsFull

/-! # The critical-cycle equation from transported full fibers -/

public section

universe u

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F L : Type u} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
  (e : Place K F ≃ Place K L)
  [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K L]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K L]
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
  {m : ℕ} {W : Divisor K F} {W' : Divisor K L} {X : Fin 3 → Divisor K F}

include he

/-- A single choice of the multiplier suffices on the two curves. -/
theorem avoidsTheta_domCongr (p : Place K F) (ha : AvoidsTheta m X) :
    AvoidsTheta m (divisorTuple e _ X) := by
  intro j
  obtain ⟨Q, R, h⟩ := ha j
  refine ⟨e Q, e R, ?_⟩
  rw [divisorTuple_apply, ← domCongr_single_place e, ← domCongr_single_place e,
    ← map_sub, ← map_nsmul, ← map_add, onTheta_domCongr_iff e he p]
  exact h

/-- Once full fibers are characterized geometrically on each side, the
conormal dependence locus agrees on every reduced regular triple. -/
theorem criticalCycle_domCongr_iff_of_full_iff (hw : IsCanonicalClass W)
    (hw' : IsCanonicalClass W') (hg : 2 ≤ genusFF K F) (hm : m ≠ 0)
    (hf : ∀ A : Fin 3 → Divisor K F, ∀ C : Cells (3 * genusFF K F) → Divisor K F,
      Full m A C ↔ TransverseFiber m W A C)
    (hf' : ∀ A : Fin 3 → Divisor K L, ∀ C : Cells (3 * genusFF K L) → Divisor K L,
      Full m A C ↔ TransverseFiber m W' A C)
    (hx : ∀ j, ReducedStar (X j)) (ha : AvoidsTheta m X) (P : Fin 3 → Place K F) :
    IsCriticalCycle W' (divisorTuple e _ X) (pointTuple e _ P) ↔ IsCriticalCycle W X P := by
  have hgen := genusFF_eq_of_principal e he (P 0)
  have hx' : ∀ j, ReducedStar (divisorTuple e _ X j) :=
    fun j => (reducedStar_domCongr_iff e he (P 0) (X j)).mpr (hx j)
  have ha' := avoidsTheta_domCongr e he (P 0) ha
  have hg' : 2 ≤ genusFF K L := hgen ▸ hg
  apply not_iff_not.mp
  rw [← meetsFull_iff_not_critical_of_full_iff hw hg hm hf hx ha,
    ← meetsFull_iff_not_critical_of_full_iff hw' hg' hm hf' hx' ha',
    ← hgen, meetsFull_domCongr_iff e he (P 0)]

end AlgebraicCurve.Divisor.ThetaCycle
