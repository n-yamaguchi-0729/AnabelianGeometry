/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCycleCriticalTransfer
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaFull

/-! # Detecting and transporting critical cycles by principal divisors -/

public section

universe u

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
  {m : ℕ} {W : Divisor K F} {X : Fin 3 → Divisor K F}

/-- A reduced regular configuration avoids the critical locus precisely
when it occurs in a full cyclic fiber. -/
theorem meetsFull_iff_not_critical (hw : IsCanonicalClass W)
    (hg : 2 ≤ genusFF K F) (hm : m ≠ 0) (hz : (m : K) = 0)
    (hx : ∀ j, ReducedStar (X j)) (ha : AvoidsTheta m X) (P : Fin 3 → Place K F) :
    MeetsFull (3 * genusFF K F) m X P ↔ ¬ IsCriticalCycle W X P :=
  meetsFull_iff_not_critical_of_full_iff hw hg hm
    (full_iff_transverse (P 0) hw hg hm hz) hx ha

variable {L : Type u} [Field L] [Algebra K L] [IsCurveOver K L] [Algebra.EssFiniteType K L]
  (e : Place K F ≃ Place K L)
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
  {W' : Divisor K L}

include he in
/-- A bijection preserving principal divisors transports the critical-cycle
equations. The multiplier is chosen only on the source curve. -/
theorem criticalCycle_domCongr_iff (hw : IsCanonicalClass W) (hw' : IsCanonicalClass W')
    (hg : 2 ≤ genusFF K F) (hm : m ≠ 0) (hz : (m : K) = 0)
    (hx : ∀ j, ReducedStar (X j)) (ha : AvoidsTheta m X) (P : Fin 3 → Place K F) :
    IsCriticalCycle W' (divisorTuple e _ X) (pointTuple e _ P) ↔ IsCriticalCycle W X P := by
  have hg' : 2 ≤ genusFF K L := (genusFF_eq_of_principal e he (P 0)) ▸ hg
  exact criticalCycle_domCongr_iff_of_full_iff e he hw hw' hg hm
    (full_iff_transverse (P 0) hw hg hm hz)
    (full_iff_transverse (e (P 0)) hw' hg' hm hz) hx ha P

end AlgebraicCurve.Divisor.ThetaCycle
