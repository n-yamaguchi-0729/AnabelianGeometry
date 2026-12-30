/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Henselian
public import Nyll.ValuedFieldTheory.Valuation.Henselian.RingEquiv
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! # The valuation on the fraction field of a Henselian DVR -/

@[expose] public section

noncomputable section

namespace ValuationTheory.DiscreteValuationField

universe u v w

variable (R : Type u) (K : Type v)
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "ν" =>
  IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)

/-- A DVR automorphism preserves the valuation of its own fraction field. -/
theorem dvr_fractionRingEquiv_isEquiv (e : R ≃+* R) :
    let σ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv e
    (ν).IsEquiv ((ν).comap σ.toRingHom) := by
  intro σ
  apply (_root_.Valuation.isEquiv_iff_valuationSubring _ _).mpr
  apply SetLike.ext
  intro x
  change x ∈ (ν).valuationSubring ↔ σ x ∈ (ν).valuationSubring
  let ι := IsDiscreteValuationRing.equivValuationSubring (A := R) (K := K)
  have hι (t : R) : (ι t : K) = algebraMap R K t := rfl
  have hσ (t : R) : σ (algebraMap R K t) = algebraMap R K (e t) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e t
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := ι.surjective ⟨x, hx⟩
    have he : (ι (e r) : K) = σ x :=
      (hι (e r)).trans ((hσ r).symm.trans
        (congrArg σ ((hι r).symm.trans (congrArg Subtype.val hr))))
    exact he ▸ (ι (e r)).property
  · intro hx
    obtain ⟨r, hr⟩ := ι.surjective ⟨σ x, hx⟩
    have he : σ (ι (e.symm r) : K) = σ x := by
      rw [hι, hσ, e.apply_symm_apply, ← hι]
      exact congrArg Subtype.val hr
    exact (σ.injective he) ▸ (ι (e.symm r)).property

/-- The normalized valuation of the given Henselian DVR on its own fraction field. -/
noncomputable def henselianDVFOfFractionRing
    [HenselianRing R (IsLocalRing.maximalIdeal R)] :
    HenselianDVF.{v, 0} K := by
  let : (ν).IsRankOneDiscrete := IsDiscreteValuationRing.isRankOneDiscrete R K
  let V : DVF.{v, 0} K := ⟨WithZero (Multiplicative ℤ), ν⟩
  let : HenselianRing V.valuationSubring V.maximalIdeal :=
    Henselian.henselianRing_maximalIdeal_of_ringEquiv
      (IsDiscreteValuationRing.equivValuationSubring (A := R) (K := K))
  exact ⟨V⟩

end ValuationTheory.DiscreteValuationField
