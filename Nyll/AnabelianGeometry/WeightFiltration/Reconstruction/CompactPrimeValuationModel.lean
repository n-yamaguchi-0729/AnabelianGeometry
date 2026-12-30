/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompactPrimeValuation
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ProperMarkTargets

/-! # The compact integral models at a prime-residue valuation -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing

namespace AnabelianGeometry.WeightFiltration

/-- A single auxiliary section on the source suffices to find a common
prime-residue valuation and actual models lifting every residue isomorphism.
The chosen valuation avoids all the prescribed bad characteristics. -/
theorem exists_compactPrimeValuation_of_auxiliarySection
    (k Ω : Type) [Field k] [CharZero k] [Field.FG k] [Field Ω] [Algebra k Ω]
    [IsSepClosure k Ω] [IsAlgClosed Ω] [CharZero Ω] (E : FiniteGaloisIntermediateField k Ω)
    (T : Subalgebra ℤ E) (hT : T.FG) [IsFractionRing T E]
    {C D : Scheme} [IsIntegral D] (c : C ⟶ Spec (.of T)) (d : D ⟶ Spec (.of T))
    [IsProper c] [IsProper d] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyConnected c] [GeometricallyConnected d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (m : Spec (.of T) ⟶ C) (hm : m ≫ c = 𝟙 _)
    (hC : 2 ≤ SmoothProperCurve.geometricGenus E (pullback.snd c (Spec.algebraMap T E)))
    (hD : 2 ≤ SmoothProperCurve.geometricGenus E (pullback.snd d (Spec.algebraMap T E)))
    (bad : Finset ℕ) :
    ∃ (F : FiniteGaloisIntermediateField k Ω) (hEF : E ≤ F),
      let L := IntermediateField.extendScalars ((FiniteGaloisIntermediateField.le_iff E F).mp hEF)
      ∃ (p : ℕ), p.Prime ∧ p ∉ bad ∧ ∃ v : Valuation L (WithZero (Multiplicative ℤ)),
        v.IsRankOneDiscrete ∧ Nonempty (ResidueField v.valuationSubring ≃+* ZMod p) ∧
        ∃ η : T →+* v.valuationSubring,
          v.valuationSubring.subtype.comp η = (algebraMap E L).comp T.val.toRingHom ∧
          let A := v.valuationSubring
          let s := Spec.map (CommRingCat.ofHom (residue A))
          let a := Spec.map (CommRingCat.ofHom η)
          ∃ (X Y : Scheme) (f : X ⟶ Spec (.of A)) (g : Y ⟶ Spec (.of A)) (u : X ⟶ C) (w : Y ⟶ D),
            IsPullback u f c a ∧ IsPullback w g d a ∧ CompactResidueLift s f g := by
  have : Algebra.FiniteType ℤ T := T.fg_iff_finiteType.mp hT
  obtain ⟨J, hEJ, aux⟩ := exists_finite_proper_mark_targets k Ω E c d m hm hC hD
  let : Algebra E J := inferInstanceAs (Algebra E (finiteGaloisOverStage hEJ))
  change ∃ (I : Type) (_ : Finite I) (R : Subalgebra ℤ J), R.FG ∧ IsFractionRing R J ∧
      ∃ (ψ : T →+* R) (q : I → (Spec (.of R) ⟶ D)) (r : R),
        (algebraMap R J).comp ψ = (algebraMap E J).comp (algebraMap T E) ∧
        (∀ i, q i ≫ d = Spec.map (CommRingCat.ofHom ψ)) ∧
        r ≠ 0 ∧ ∀ {p : ℕ} [Fact p.Prime] (χ : R →+* ZMod p), χ r ≠ 0 →
          ∀ y : Spec (.of (ZMod p)) ⟶ D, y ≫ d =
            Spec.map (CommRingCat.ofHom χ) ≫ Spec.map (CommRingCat.ofHom ψ) →
          MarkedIsomorphismAt c d (y ≫ d) ((y ≫ d) ≫ m) y →
          ∃ i, y = Spec.map (CommRingCat.ofHom χ) ≫ q i at aux
  obtain ⟨I, hI, R, hR, hfrac, ψ, q, r, hψ, hq, hr, hcov⟩ := aux
  let b := Spec.map (CommRingCat.ofHom ψ)
  let cR := pullback.snd c b
  let dR := pullback.snd d b
  have : IsProper cR := inferInstanceAs (IsProper (pullback.snd c b))
  have : IsProper dR := inferInstanceAs (IsProper (pullback.snd d b))
  have : GeometricallyConnected cR := inferInstanceAs (GeometricallyConnected (pullback.snd c b))
  have : GeometricallyConnected dR := inferInstanceAs (GeometricallyConnected (pullback.snd d b))
  have : GeometricallyIntegral cR := inferInstanceAs (GeometricallyIntegral (pullback.snd c b))
  have : GeometricallyIntegral dR := inferInstanceAs (GeometricallyIntegral (pullback.snd d b))
  have : SmoothOfRelativeDimension 1 cR :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c b) inferInstance
  have : SmoothOfRelativeDimension 1 dR :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback d b) inferInstance
  have hgen : Spec.algebraMap R J ≫ b = Spec.algebraMap E J ≫ Spec.algebraMap T E := by
    unfold b
    simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun t : T →+* J => Spec.map (CommRingCat.ofHom t)) hψ
  have hgc : 2 ≤ SmoothProperCurve.geometricGenus J (pullback.snd cR (Spec.algebraMap R J)) := by
    have h := geometricGenus_over_intermediate_model (IsPullback.of_hasPullback c b) hgen
    exact hC.trans_eq ((geometricGenus_of_fieldFibre_tower (K := J) c
      (Spec.algebraMap T E) rfl).symm.trans h.symm)
  have hgd : 2 ≤ SmoothProperCurve.geometricGenus J (pullback.snd dR (Spec.algebraMap R J)) := by
    have h := geometricGenus_over_intermediate_model (IsPullback.of_hasPullback d b) hgen
    exact hD.trans_eq ((geometricGenus_of_fieldFibre_tower (K := J) d
      (Spec.algebraMap T E) rfl).symm.trans h.symm)
  let mR := baseChangeBoundarySection c b m hm
  have hmR : mR ≫ cR = 𝟙 _ := baseChangeBoundarySection_snd c b m hm
  let n (i : I) := pullback.lift (q i) (𝟙 _) ((hq i).trans (Category.id_comp b).symm)
  have hn (i : I) : n i ≫ dR = 𝟙 _ := pullback.lift_snd ..
  have hcover {p : ℕ} [Fact p.Prime] (χ : R →+* ZMod p) (hχ : χ r ≠ 0) :
      MarkImageCover cR dR mR n (Spec.map (CommRingCat.ofHom χ)) :=
    markImageCover_of_cartesian (n := q) _ (IsPullback.of_hasPullback c b)
      (IsPullback.of_hasPullback d b) hmR hn (baseChangeBoundarySection_fst c b m hm)
      (fun _ => pullback.lift_fst ..) (hcov χ hχ)
  obtain ⟨F, hJF, p, hp, hpBad, v, hv, he, η, hη, hLift⟩ :=
    exists_compactPrimeValuation_of_targetSections k Ω J R hR cR dR mR n hmR hn
      hgc hgd r hr hcover bad
  let a := Spec.map (CommRingCat.ofHom η)
  have hab : a ≫ b = Spec.map (CommRingCat.ofHom (η.comp ψ)) := by
    unfold a b
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have hc := (IsPullback.of_hasPullback cR a).paste_horiz (IsPullback.of_hasPullback c b)
  have hd := (IsPullback.of_hasPullback dR a).paste_horiz (IsPullback.of_hasPullback d b)
  rw [hab] at hc hd
  refine ⟨F, hEJ.trans hJF, p, hp, hpBad, v, hv, he, η.comp ψ, ?_, _, _, _, _, _, _, hc, hd,
    hLift⟩
  apply RingHom.ext
  intro t
  exact (RingHom.congr_fun hη (ψ t)).trans
    (congrArg (algebraMap J (IntermediateField.extendScalars
      ((FiniteGaloisIntermediateField.le_iff J F).mp hJF))) (RingHom.congr_fun hψ t))

end AnabelianGeometry.WeightFiltration
