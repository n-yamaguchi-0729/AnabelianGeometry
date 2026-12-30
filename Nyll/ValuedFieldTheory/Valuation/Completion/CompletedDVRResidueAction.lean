/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Completion.HenselianDVRFractionAction
public import Nyll.ValuedFieldTheory.Valuation.Completion.CompletionValuationSubringAction
public import Nyll.ValuedFieldTheory.Valuation.Completion.ValuationRingResidueComparison
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Residue actions of a completed Henselian DVR -/

@[expose] public section

noncomputable section

open IsLocalRing

namespace ValuationTheory.DiscreteValuationField

universe u v

/-- The action on a completed DVR restricts to the original ring and induces
the original residue automorphism under the canonical residue comparison. -/
theorem exists_valuationCompletion_localRing_residue_action
    (R : Type u) (K : Type v)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [HenselianRing R (IsLocalRing.maximalIdeal R)] (e : R ≃+* R) :
    let V := henselianDVFOfFractionRing R K
    let Khat := V.valuation.Completion
    let w : _root_.Valuation Khat V.ValueGroup := Valued.v
    let O := w.valuationSubring
    let σ : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv e
    let hσ := dvr_fractionRingEquiv_isEquiv R K e
    let τ := V.toDVF.completionValuationSubringEquiv σ hσ
    let _ : IsLocalHom e.toRingHom :=
      isLocalHom_of_leftInverse e.symm.toRingHom e.symm_apply_apply
    let _ : IsLocalHom τ.toRingHom :=
      isLocalHom_of_leftInverse τ.symm.toRingHom τ.symm_apply_apply
    ∃ (i : R →+* O) (_ : IsLocalHom i)
      (b : ResidueField R ≃+* ResidueField O),
      O.subtype.comp i = (algebraMap K Khat).comp (algebraMap R K) ∧
      τ.toRingHom.comp i = i.comp e.toRingHom ∧
      b.toRingHom = ResidueField.map i ∧
      (ResidueField.map τ.toRingHom).comp b.toRingHom =
        b.toRingHom.comp (ResidueField.map e.toRingHom) := by
  intro V Khat w O σ hσ τ heLocal hτLocal
  let W := V.valuationSubring
  let i₁ : R ≃+* W := IsDiscreteValuationRing.equivValuationSubring (A := R) (K := K)
  let _ : V.valuation.HasExtension w := Valuation.completion_hasExtension V.valuation
  let i₂ : W →+* O := algebraMap W O
  let i : R →+* O := i₂.comp i₁.toRingHom
  let _ : IsLocalHom i₁.toRingHom :=
    isLocalHom_of_leftInverse i₁.symm.toRingHom i₁.symm_apply_apply
  let _ : IsLocalHom i := RingHom.isLocalHom_comp _ _
  let b : ResidueField R ≃+* ResidueField O := (ResidueField.mapEquiv i₁).trans
    (Valuation.completionResidueFieldEquiv V.valuation)
  have hFrac (t : R) : ((i t : O) : Khat) = algebraMap K Khat (algebraMap R K t) := rfl
  have hi : τ.toRingHom.comp i = i.comp e.toRingHom := by
    apply RingHom.ext
    intro t
    apply Subtype.ext
    change ((τ (i t) : O) : Khat) = (i (e t) : Khat)
    have h := DVF.completionValuationSubringEquiv_coe V.toDVF σ hσ (i t)
    exact h.trans ((congrArg (V.toDVF.completionRingEquiv V.toDVF σ hσ) (hFrac t)).trans
      ((DVF.completionRingEquiv_algebraMap V.toDVF V.toDVF σ hσ (algebraMap R K t)).trans
        ((congrArg (algebraMap K Khat)
          (IsFractionRing.ringEquivOfRingEquiv_algebraMap e t)).trans (hFrac (e t)).symm)))
  have hb : b.toRingHom = ResidueField.map i := by
    apply RingHom.ext
    intro z
    obtain ⟨t, rfl⟩ := residue_surjective z
    change ResidueField.map i₂ (ResidueField.map i₁.toRingHom (residue R t)) =
      ResidueField.map i (residue R t)
    rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue]
    rfl
  refine ⟨i, inferInstance, b, RingHom.ext hFrac, hi, hb, ?_⟩
  rw [hb]
  apply RingHom.ext
  intro z
  obtain ⟨t, rfl⟩ := residue_surjective z
  change ResidueField.map τ.toRingHom (ResidueField.map i (residue R t)) =
    ResidueField.map i (ResidueField.map e.toRingHom (residue R t))
  simp only [ResidueField.map_residue]
  exact congrArg (residue O) (RingHom.congr_fun hi t)

end ValuationTheory.DiscreteValuationField
