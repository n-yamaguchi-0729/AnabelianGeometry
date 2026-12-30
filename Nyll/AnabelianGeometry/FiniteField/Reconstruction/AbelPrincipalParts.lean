/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPrincipalPartValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelWeightedEvaluation

/-! # Solvability of simple principal parts by weighted evaluations of all canonical sections -/

public section

namespace AlgebraicCurve.Divisor

open LSpace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [IsAlgClosed K]
  [Algebra.EssFiniteType K F] {W : Divisor K F} {w : Place K F → K}

/-- Prescribe coefficients on a finite set and require regularity elsewhere.
The only obstructions are the weighted sums against the canonical system. -/
theorem ResidueWeights.principal_parts_iff (hr : ResidueWeights W w)
    (hw : IsCanonicalClass W) (hn : ∀ P, w P ≠ 0)
    (s : Finset (Place K F)) (u : Place K F → K) (hs : ∀ P ∉ s, u P = 0) :
    (∃ r : F, ∀ P : Place K F, r - algebraMap K F (u P) / P.uniformizer ∈ P.toValuationSubring) ↔
      ∀ α : LSpace W, (∑ P ∈ s, w P * u P * evalAtPoint W P α) = 0 :=
  (exists_principal_parts_iff_evaluation s u hs).trans (hr.evaluation_iff hw hn s u)

/-- For a fixed canonical divisor the same nonzero weights work for all
finitely supported families of simple principal parts. -/
theorem IsCanonicalClass.exists_principal_part_weights (hw : IsCanonicalClass W)
    (O : Place K F) :
    ∃ w : Place K F → K, (∀ P, w P ≠ 0) ∧ ∀ u : Place K F →₀ K,
      (∃ r : F, ∀ P : Place K F,
        r - algebraMap K F (u P) / P.uniformizer ∈ P.toValuationSubring) ↔
      ∀ α : LSpace W, (∑ P ∈ u.support, w P * u P * evalAtPoint W P α) = 0 := by
  obtain ⟨w, hn, hr⟩ := hw.exists_residue_weights O
  exact ⟨w, hn, fun u => ResidueWeights.principal_parts_iff hr hw hn u.support u
    (fun _ h => Finsupp.notMem_support_iff.mp h)⟩

end AlgebraicCurve.Divisor
