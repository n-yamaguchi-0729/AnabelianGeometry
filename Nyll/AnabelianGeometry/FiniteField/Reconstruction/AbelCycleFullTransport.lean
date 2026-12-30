/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCycleSupportTransport

/-! # Full cyclic theta fibers are determined by principal divisors -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
  (e : Place K F ≃ Place K L)
  [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K L]
  [Algebra.EssFiniteType K F] [Algebra.EssFiniteType K L]
  (he : ∀ D : Divisor K F, IsPrincipal (Finsupp.domCongr e D) ↔ D.IsPrincipal)
  (p : Place K F)

include he p

/-- All competing fibers are transported by the
induced equivalences on the main and auxiliary divisor tuples. -/
theorem full_domCongr_iff {n : ℕ} (m : ℕ) (A : Fin 3 → Divisor K F) (C : Cells n → Divisor K F) :
    Full m (divisorTuple e _ A) (divisorTuple e _ C) ↔ Full m A C := by
  unfold Full
  rw [admissible_domCongr_iff e he p]
  refine and_congr_right fun _ => Iff.symm ?_
  refine (divisorTuple e (Fin 3)).forall_congr fun B => ?_
  refine (divisorTuple e (Cells n)).forall_congr fun D => ?_
  rw [admissible_domCongr_iff e he p, support_ncard_domCongr e he p,
    support_ncard_domCongr e he p]

/-- The existence of auxiliary coordinates in a full fiber only depends on
the given class of principal divisors and the marked points. -/
theorem meetsFull_domCongr_iff (n m : ℕ) (X : Fin 3 → Divisor K F) (P : Fin 3 → Place K F) :
    MeetsFull n m (divisorTuple e _ X) (pointTuple e _ P) ↔ MeetsFull n m X P := by
  unfold MeetsFull
  symm
  refine (divisorTuple e (Fin 3)).exists_congr fun A => ?_
  refine (divisorTuple e (Cells n)).exists_congr fun C => ?_
  refine (pointTuple e (Cells n)).exists_congr fun Z => ?_
  have h := mem_support_domCongr_iff e he p m A C (P, Z)
  change (pointTuple e _ P, pointTuple e _ Z) ∈ support m _ _ ↔ _ at h
  rw [full_domCongr_iff e he p, h, mainClass_domCongr, (divisorTuple e _).injective.eq_iff]

end AlgebraicCurve.Divisor.ThetaCycle
