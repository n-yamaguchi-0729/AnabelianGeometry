/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional

import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental

/-!
# A transcendental coordinate takes every constant at some place
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_exists_ord_sub_algebraMap_pos_of_transcendental

open AlgebraicCurve
open scoped IntermediateField

namespace POV

theorem transcendental_sub_algebraMap {K M : Type*} [Field K] [Field M] [Algebra K M] {t : M} (ht :
  Transcendental K t) (c : K) :
    Transcendental K (t - algebraMap K M c) := by
  intro h
  exact ht (by simpa only [sub_add_cancel] using h.add (isAlgebraic_algebraMap c))

theorem not_isUnit_of_transcendental {K M : Type*} [Field K] [Field M] [Algebra K M] {f : M} (hf :
  Transcendental K f) :
    ¬ IsUnit (⟨f, Algebra.subset_adjoin (Set.mem_singleton f)⟩ : Algebra.adjoin K ({f} : Set M)) :=
      by
  intro h
  exact Polynomial.not_isUnit_X (by
    simpa only [Polynomial.algEquivOfTranscendental_symm_gen] using
      h.map (Polynomial.algEquivOfTranscendental K f hf).symm)

end POV

open POV in
theorem _root_.AlgebraicCurve.Place.exists_ord_sub_algebraMap_pos_of_transcendental {K M : Type*}
  [Field K] [Field M] [Algebra K M] (t : M) (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ M] [Algebra.IsSeparable K⟮t⟯ M] (c : K) :
    ∃ v : AlgebraicCurve.Place K M, 0 < v.ord (t - algebraMap K M c) := by
  let y := t - algebraMap K M c
  have hy : Transcendental K y := transcendental_sub_algebraMap ht c
  have hyinv : Transcendental K y⁻¹ := by
    intro h
    exact hy (by simpa only [inv_inv] using h.inv)
  let _ := AlgebraicCurve.finiteDimensional_adjoin_of_transcendental t hyinv
  obtain ⟨v, hv⟩ := Place.exists_ord_neg_of_transcendental_of_finiteDimensional y⁻¹ hyinv
  rw [v.ord_inv] at hv
  exact ⟨v, neg_lt_zero.mp hv⟩

end AlgebraicCurves.Places.Proofs.Place_exists_ord_sub_algebraMap_pos_of_transcendental
end ProofImplementation
