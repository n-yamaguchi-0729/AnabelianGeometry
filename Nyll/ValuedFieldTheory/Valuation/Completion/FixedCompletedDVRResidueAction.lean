/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Completion.CompletedDVRResidueAction

/-! # Fixed comparison maps for the residue of a completed Henselian DVR -/

public section

noncomputable section

open IsLocalRing

namespace ValuationTheory.DiscreteValuationField

universe u v

/-- The inclusion of the original DVR and the residue equivalence can be
chosen once for all its automorphisms. -/
theorem exists_fixed_valuationCompletion_localRing_residue_action
    (R : Type u) (K : Type v)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [HenselianRing R (maximalIdeal R)] :
    let W := henselianDVFOfFractionRing R K
    let E := W.valuation.Completion
    let w : Valuation E W.ValueGroup := Valued.v
    let O := w.valuationSubring
    ∃ (i : R →+* O) (_ : IsLocalHom i) (b : ResidueField R ≃+* ResidueField O),
      O.subtype.comp i = (algebraMap K E).comp (algebraMap R K) ∧
      b.toRingHom = ResidueField.map i ∧
      ∀ e : R ≃+* R,
        let σ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv e
        let hσ := dvr_fractionRingEquiv_isEquiv R K e
        let τ := W.toDVF.completionValuationSubringEquiv σ hσ
        τ.toRingHom.comp i = i.comp e.toRingHom ∧
          b.trans (ResidueField.mapEquiv τ) = (ResidueField.mapEquiv e).trans b := by
  intro W E w O
  obtain ⟨i, hi, b, hFrac, _, hb, _⟩ :=
    exists_valuationCompletion_localRing_residue_action R K (RingEquiv.refl R)
  let : IsLocalHom i := hi
  refine ⟨i, hi, b, hFrac, hb, ?_⟩
  intro e σ hσ τ
  obtain ⟨i', hi', b', hFrac', hAction, hb', hRes⟩ :=
    exists_valuationCompletion_localRing_residue_action R K e
  have hiEq : i' = i := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    exact RingHom.congr_fun (hFrac'.trans hFrac.symm) x
  subst i'
  have hbEq : b' = b :=
    RingEquiv.ext fun x => RingHom.congr_fun (hb'.trans hb.symm) x
  subst b'
  exact ⟨hAction, RingEquiv.ext fun x => RingHom.congr_fun hRes x⟩

end ValuationTheory.DiscreteValuationField
