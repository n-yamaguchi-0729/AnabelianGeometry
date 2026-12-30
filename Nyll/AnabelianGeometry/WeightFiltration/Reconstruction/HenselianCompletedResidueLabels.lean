/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.HenselianResidueAction

/-! # The actual henselian residue label on a fixed completed residue field -/

public section

noncomputable section

open IsLocalRing RamificationTheory.HilbertRamification.ValuationSubring

namespace AnabelianGeometry.WeightFiltration

/-- The comparison of residue fields identifies the original residue action
with a surjective homomorphism on the completed coefficients. The chosen
comparison determines the labels of all compatible ring automorphisms. -/
theorem exists_henselianCompletedResidueLabels
    {K L Γ Δ κ : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L] [Field κ]
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
    (v : Valuation K Γ) (w : Valuation L Δ) [v.HasExtension w]
    [HenselianRing v.valuationSubring (maximalIdeal v.valuationSubring)]
    [Algebra (ResidueField v.valuationSubring) κ]
    (e : κ ≃+* ResidueField w.valuationSubring)
    (he : e.toRingHom.comp (algebraMap (ResidueField v.valuationSubring) κ) =
      algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) :
    ∃ ρ : Gal(L/K) →* Gal(κ/ResidueField v.valuationSubring),
      Function.Surjective ρ ∧
      ∀ σ : Gal(L/K),
        (ρ σ).toRingEquiv.trans e = e.trans (henselianResidueAction v w σ).toRingEquiv := by
  let E : κ ≃ₐ[ResidueField v.valuationSubring] ResidueField w.valuationSubring :=
    AlgEquiv.ofCommutes e (RingHom.congr_fun he)
  let C := AlgEquiv.autCongr E.symm
  let ρ : Gal(L/K) →* Gal(κ/ResidueField v.valuationSubring) :=
    C.toMonoidHom.comp (henselianResidueAction v w)
  refine ⟨ρ, C.surjective.comp (henselianResidueAction_surjective v w), ?_⟩
  intro σ
  apply RingEquiv.ext
  intro z
  change E (E.symm (henselianResidueAction v w σ (E z))) =
    henselianResidueAction v w σ (E z)
  exact E.apply_symm_apply _

end AnabelianGeometry.WeightFiltration
