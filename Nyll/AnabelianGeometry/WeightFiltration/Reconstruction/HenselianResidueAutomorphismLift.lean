/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.HenselianResidueAction

/-! # A field and valuation-ring lift of the actual residue automorphism -/

public section

noncomputable section

open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring

namespace AnabelianGeometry.WeightFiltration

/-- Lift a specified automorphism of the actual residue extension to the same
Galois automorphism and valuation-ring automorphism on both sides of the
field and residue squares. -/
theorem exists_henselian_lift_of_residueAutomorphism
    {K L Γ Δ : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    (v : Valuation K Γ) (w : Valuation L Δ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    (s : Gal(ResidueField w.valuationSubring/ResidueField v.valuationSubring)) :
    ∃ (σ : Gal(L/K)) (τ : w.valuationSubring ≃ₐ[v.valuationSubring] w.valuationSubring),
      henselianResidueAction v w σ = s ∧
      (∀ a : w.valuationSubring,
        σ (algebraMap w.valuationSubring L a) = algebraMap w.valuationSubring L (τ a)) ∧
      ∀ a : w.valuationSubring,
        residue w.valuationSubring (τ a) = s (residue w.valuationSubring a) := by
  let H := v.valuationSubring
  let R := w.valuationSubring
  obtain ⟨σ, hσ⟩ := henselianResidueAction_surjective v w s
  let d := henselianGalToDecomposition v w σ
  let τ : R ≃ₐ[H] R :=
    AlgEquiv.ofCommutes (MulSemiringAction.toRingEquiv (decompositionGroup K R) R d)
      fun a => Subtype.ext (σ.commutes (a : K))
  refine ⟨σ, τ, hσ, fun _ => rfl, fun a => ?_⟩
  change residue R (d • a) = s (residue R a)
  rw [← henselianResidueAction_residue v w σ a, hσ]

end AnabelianGeometry.WeightFiltration
