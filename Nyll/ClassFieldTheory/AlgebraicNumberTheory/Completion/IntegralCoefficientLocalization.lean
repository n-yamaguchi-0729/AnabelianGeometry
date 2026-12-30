/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Completion.AdicCompletion
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Localizing the integral coefficients of a finite-place model -/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField

namespace AlgebraicNumberTheory.PrimeSelection

/-- Coefficients integral in the chosen completion already lie in the
original valuation ring at that prime, with the same units. -/
theorem exists_integralCoefficients_in_originalValuationRing
    {F R : Type} [Field F] [NumberField F] [CommRing R]
    (v : HeightOneSpectrum (𝓞 F)) (ρ : R →+* F)
    (f : R →+* v.adicCompletionIntegers F)
    (hf : ∀ a, (f a : v.adicCompletion F) = algebraMap F (v.adicCompletion F) (ρ a)) :
    ∃ g : R →+* (v.valuation F).valuationSubring,
      (∀ a, (g a : F) = ρ a) ∧ ∀ a, IsUnit (g a) ↔ IsUnit (f a) := by
  let A := (v.valuation F).valuationSubring
  let C := v.adicCompletion F
  let w : Valuation C (WithZero (Multiplicative ℤ)) := Valued.v
  have hval (a : R) : w (f a : C) = v.valuation F (ρ a) := by
    rw [hf a]
    exact v.valuedAdicCompletion_eq_valuation' (ρ a)
  let g : R →+* A := ρ.codRestrict A.toSubring fun a => by
    change v.valuation F (ρ a) ≤ 1
    rw [← hval a]
    exact (f a).property
  refine ⟨g, fun _ => rfl, ?_⟩
  intro a
  have h₁ : IsUnit (g a) ↔ v.valuation F (ρ a) = 1 :=
    (Valuation.valuationSubring.integers (v.valuation F)).isUnit_iff_valuation_eq_one
  have h₂ : IsUnit (f a) ↔ w (f a : C) = 1 :=
    (Valuation.valuationSubring.integers w).isUnit_iff_valuation_eq_one
  rw [hval] at h₂
  exact h₁.trans h₂.symm

end AlgebraicNumberTheory.PrimeSelection
