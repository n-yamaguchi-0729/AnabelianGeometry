/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Mathlib.RingTheory.Ideal.GoingUp
import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension
import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-! # Extensions of places -/

@[expose] public section

namespace AlgebraicCurve.Place

theorem exists_comap_eq_toValuationSubring {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] (v : Place K F) :
    ∃ w : Place K F', w.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring := by
  obtain ⟨w, hw⟩ := exists_restrict_eq (M := F') v
  exact ⟨w, congrArg Place.toValuationSubring hw⟩

/-- Chevalley extension with algebraic enlargement of the constants.
The function field only needs a finite parameter over the new constants. -/
theorem exists_comap_of_algebraic_constants
    {κ L k E : Type*} [Field κ] [Field L] [Field k] [Field E]
    [Algebra κ k] [Algebra k E] [Algebra κ E] [IsScalarTower κ k E]
    [Algebra κ L] [Algebra L E] [IsScalarTower κ L E] [Algebra.IsAlgebraic κ L]
    (x : E) [FiniteDimensional (IntermediateField.adjoin L ({x} : Set E)) E]
    (W : ValuationSubring k) (hW : W ≠ ⊤) (hκ : ∀ a : κ, algebraMap κ k a ∈ W) :
    ∃ w : Place L E, w.toValuationSubring.comap (algebraMap k E) = W := by
  obtain ⟨V, _, _, hV⟩ :=
    ValuationTheory.DiscreteValuationField.Valuation.exists_extension_valuationSubring
      (L := E) W.valuation
  have hcomap : V.comap (algebraMap k E) = W := by
    ext a
    change algebraMap k E a ∈ V.toSubring ↔ a ∈ W
    simpa only [ValuationSubring.valuationSubring_valuation] using hV a
  have proper : V ≠ ⊤ := by
    intro top
    apply hW
    rw [← hcomap, top]
    exact top_unique fun a _ => ValuationSubring.mem_comap.mpr (ValuationSubring.mem_top _)
  have full : V.comap (algebraMap L E) = ⊤ := by
    apply ValuationSubring.eq_top_of_comap_eq_top (K := κ)
    apply top_unique
    intro a _
    change algebraMap L E (algebraMap κ L a) ∈ V
    rw [← IsScalarTower.algebraMap_apply κ L E, IsScalarTower.algebraMap_apply κ k E]
    change algebraMap κ k a ∈ V.comap (algebraMap k E)
    rw [hcomap]
    exact hκ a
  have constants (a : L) : algebraMap L E a ∈ V := by
    change a ∈ V.comap (algebraMap L E)
    rw [full]
    exact ValuationSubring.mem_top a
  obtain ⟨w, hw, _⟩ := (uniquePlace_iff_proper x V constants).mpr proper
  exact ⟨w, by rw [hw, hcomap]⟩

theorem exists_comap_toValuationSubring_eq_of_ne_top_of_isAlgebraic
    {κ : Type*} [Field κ] {k : Type*} [Field k] {E : Type*} [Field E]
    [Algebra κ k] [Algebra k E] [Algebra κ E] [IsScalarTower κ k E] [Algebra.IsAlgebraic k E]
    (x : E) [FiniteDimensional ↥(IntermediateField.adjoin κ ({x} : Set E)) E]
    (W : ValuationSubring k) (hW : W ≠ ⊤) (hκ : ∀ a : κ, algebraMap κ k a ∈ W) :
    ∃ w : Place κ E, w.toValuationSubring.comap (algebraMap k E) = W := by
  exact exists_comap_of_algebraic_constants (L := κ) x W hW hκ

end AlgebraicCurve.Place
