/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaTailEvaluation
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalMultiplicity
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # The Gauss section generates the kernel of the tail evaluations -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {k : ℕ} {W D : Divisor K F}

/-- A functional vanishes on all sections vanishing along a regular
reduced theta representative if and only if it annihilates a Gauss representative. -/
theorem tail_kernel_test_iff (p : Place K F) (hw : IsCanonicalClass W)
    (hd : ReducedStar D) {t : Fin k → Place K F}
    (ht : tupleDivisor t ∈ completeLinearSystem D) {α : LSpace W} (ha : IsGaussSection D α)
    (f : Module.Dual K (LSpace W)) :
    (∀ β, tailEvaluation W t β = 0 → f β = 0) ↔ f α = 0 := by
  obtain ⟨E, he, hg⟩ := ha.incidence p hw hd.1
  have heq : E = tupleDivisor t :=
    ((ell_eq_one_iff_unique_representative p D).mp hd.1.2).unique he ht
  subst E
  have hα : α.val ∈ LSpace (W - tupleDivisor t) := by
    rw [← effective_divOf_add_iff ha.1, ← add_sub_assoc, sub_nonneg]
    exact hg.2.2.2
  have hi := (reducedStar_iff_injective hd.1 ht).mp hd
  constructor
  · exact fun h => h α ((tailEvaluation_eq_zero_iff hi α).mpr hα)
  · intro h β hβ
    obtain ⟨c, hc⟩ := exists_smul_of_ell_one (hg.1.canonical_sub p hw).2 hα ha.1
      ((tailEvaluation_eq_zero_iff hi β).mp hβ)
    have he : c • α = β := Subtype.ext hc
    rw [← he, map_smul, h, smul_zero]

end AlgebraicCurve.Divisor.ThetaCycle
