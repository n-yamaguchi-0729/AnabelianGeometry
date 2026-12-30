/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.GenericFamily
public import Nyll.NeukirchUchida.Horizontal.Cover
public import Nyll.NeukirchUchida.Horizontal.Prolongation
public import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic

/-! # Generic specializations in algebraic extensions of the rational line -/

public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter ValuationSubring WithZero

variable (F A : Type*) [Field F] [Field A] [Algebra F A]
    [Algebra (RatFunc F) A] [IsScalarTower F (RatFunc F) A]
    [Algebra.IsAlgebraic (RatFunc F) A]

/-- One place over every specialization of the line. The extension
of the rational function field may be infinite and inseparable. -/
theorem line_slices :
    ∃ U : F → ValuationSubring A, GenericFamily cofinite U ∧
      ∀ c, U c ≠ ⊤ ∧ (∀ b : F, algebraMap F A b ∈ U c) ∧
        algebraMap (RatFunc F) A RatFunc.X - algebraMap F A c ∈ (U c).nonunits := by
  obtain ⟨v, _, hv, hu⟩ := exists_valuations_over_line F (RatFunc F)
  choose U hU using fun c ↦ prolong (A := A) (v c).valuationSubring
  refine ⟨U, genericFamily_of_comap (K := RatFunc F) ?_, fun c ↦ ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      exact Eventually.of_forall fun c ↦ (ValuationSubring.comap _ _).zero_mem
    filter_upwards [hu x hx] with c hc
    rw [hU, Valuation.mem_valuationSubring_iff, hc]
  obtain ⟨hsurj, htriv, hval, _⟩ := hv c
  refine ⟨fun h ↦ ?_, fun b ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hsurj (exp 1)
    have he : a ∈ (U c).comap (algebraMap (RatFunc F) A) := by
      rw [h]
      exact mem_top _
    rw [hU, Valuation.mem_valuationSubring_iff, ha, ← exp_zero, exp_le_exp] at he
    omega
  · rw [IsScalarTower.algebraMap_apply F (RatFunc F) A]
    change algebraMap F (RatFunc F) b ∈ (U c).comap (algebraMap (RatFunc F) A)
    rw [hU, Valuation.mem_valuationSubring_iff]
    exact Valuation.IsTrivialOn.valuation_algebraMap_le_one _ _
  · let y := (RatFunc.X : RatFunc F) - algebraMap F (RatFunc F) c
    have hn : y ∈ ((U c).comap (algebraMap (RatFunc F) A)).nonunits := by
      rw [hU, mem_nonunits_iff_or]
      by_cases h₀ : y = 0
      · exact Or.inl h₀
      exact Or.inr fun h ↦ hval.not_ge (((v c).one_le_val_iff h₀).mpr
        ((v c).mem_valuationSubring_iff _ |>.mp h))
    unfold y at hn
    rw [mem_nonunits_comap_iff, map_sub, ← IsScalarTower.algebraMap_apply] at hn
    exact hn

end Nyll.NeukirchUchida.Horizontal
