/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Extensions
import StacksFrontier.RingTheory.DiscreteValuationRing.RamificationCharacterization

/-!
# Uniformizer decomposition without completeness

The valuation-subring map of a valued extension is injective and local.
Stacks 09E4 therefore gives the uniformizer decomposition for any pair of
uniformizers, even without completeness.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v w x

/-- A uniformizer of a discrete valuation field is prime in its valuation ring. -/
theorem dvfUniformizer_prime
    {K : Type u} [Field K]
    (base : DVF.{u, v} K)
    (varpi : base.valuationSubring)
    (hvarpi : base.valuation.IsUniformizer (varpi : K)) :
    Prime varpi := by
  let : IsDiscreteValuationRing base.valuationSubring :=
    base.valuationSubring_isDiscreteValuationRing
  exact ((IsDiscreteValuationRing.irreducible_iff_uniformizer varpi).mpr
    (base.maximalIdeal_eq_span_uniformizer hvarpi)).prime

private theorem dvf_isExtension
    {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [IsDiscreteValuationRing base.valuationSubring]
    [IsDiscreteValuationRing target.valuationSubring] :
    IsDiscreteValuationRing.IsExtension base.valuationSubring target.valuationSubring :=
  { toFaithfulSMul := (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (integerMap_injective base target)
    toIsLocalHom := ⟨fun a ↦ (integerMap_isUnit_iff base target a).mp⟩ }

/-- The ramification index is positive for any valued extension of DVFs (Stacks 09E4). -/
theorem dvfRamificationIndex_pos
    {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation] :
    0 < ramificationIndex base target := by
  let V := base.valuationSubring
  let W := target.valuationSubring
  let : IsDiscreteValuationRing V := base.valuationSubring_isDiscreteValuationRing
  let : IsDiscreteValuationRing W := target.valuationSubring_isDiscreteValuationRing
  let : IsDiscreteValuationRing.IsExtension V W := dvf_isExtension base target
  exact (IsDiscreteValuationRing.ramificationIndex_characterization V W).1

/-- For a specified base uniformizer in a valued extension of discrete
valuation fields, one can choose a target valuation-ring unit expressing its
image as that unit times the corresponding power of any specified target
uniformizer. -/
theorem exists_unit_mul_target_uniformizer_pow_eq_base_uniformizer_image_of_dvf
    {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    {ϖ : base.valuationSubring} {π : target.valuationSubring}
    (hϖ : base.valuation.IsUniformizer (ϖ : K))
    (hπ : target.valuation.IsUniformizer (π : L)) :
    ∃ u : target.valuationSubringˣ,
      integerMap base target ϖ =
        (u : target.valuationSubring) *
          π ^ ramificationIndex base target := by
  let V := base.valuationSubring
  let W := target.valuationSubring
  let : IsDiscreteValuationRing V := base.valuationSubring_isDiscreteValuationRing
  let : IsDiscreteValuationRing W := target.valuationSubring_isDiscreteValuationRing
  let : IsDiscreteValuationRing.IsExtension V W :=
    dvf_isExtension base target
  exact IsDiscreteValuationRing.exists_unit_algebraMap_eq_mul_pow V W
    ϖ (dvfUniformizer_prime base ϖ hϖ).irreducible
    π (dvfUniformizer_prime target π hπ).irreducible

/-- For any valued extension of discrete valuation fields, one can choose a
base uniformizer, a target uniformizer, and a target valuation-ring unit such
that the image of the base uniformizer is the unit times the target
uniformizer raised to the ramification index.  No completeness, Henselianity,
finite-dimensionality, or total-ramification hypothesis is needed. -/
theorem exists_uniformizers_unit_mul_target_uniformizer_pow_eq_base_uniformizer_image
    {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation] :
    ∃ (ϖ : base.valuationSubring) (π : target.valuationSubring)
        (u : target.valuationSubringˣ),
      base.valuation.IsUniformizer (ϖ : K) ∧
        target.valuation.IsUniformizer (π : L) ∧
          integerMap base target ϖ =
            (u : target.valuationSubring) *
              π ^ ramificationIndex base target := by
  rcases base.exists_uniformizer with ⟨ϖ, hϖ⟩
  rcases target.exists_uniformizer with ⟨π, hπ⟩
  rcases
      exists_unit_mul_target_uniformizer_pow_eq_base_uniformizer_image_of_dvf
        base target hϖ hπ with
    ⟨u, hu⟩
  exact ⟨ϖ, π, u, hϖ, hπ, hu⟩

end EtaleFundamentalGroups.Kummer

end
