/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdEqOne
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.IsAlgebraicAdjoinTranscendental
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Inverse laws for the coefficient of a differential
-/

public section

open AlgebraicCurve KaehlerDifferential

section
variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private structure ParameterFrame (K : Type*) {E : Type*} [Field K] [Field E] [Algebra K E]
  (t : E) : Prop where
  expand : ∀ ω : Ω[E⁄K], Place.diffCoeff t ω • D K E t = ω
  recover : ∀ a : E, Place.diffCoeff t (a • D K E t) = a

private theorem frame_of_separating {t : F} (ht : Transcendental K t)
    (hs : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F) :
    ParameterFrame K t := by
  have : Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F := hs
  have unique := exists_unique_smul_D_of_transcendental K t ht
  have expand := fun ω => Place.diffCoeff_smul_D (unique ω).exists
  refine ⟨expand, fun a => ?_⟩
  exact (unique (a • D K F t)).unique (expand _).symm rfl

private theorem ParameterFrame.nonzero {t : F} (h : ParameterFrame K t) :
    D K F t ≠ 0 := by
  intro e
  apply (zero_ne_one : (0 : F) ≠ 1)
  exact (h.recover 0).symm.trans ((congrArg (Place.diffCoeff t)
    (show (0 : F) • D K F t = (1 : F) • D K F t by rw [e, smul_zero, smul_zero])).trans
      (h.recover 1))

private theorem uniformFrame [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) : ParameterFrame K t :=
  frame_of_separating (v.transcendental_of_ord_ne_zero (by rw [ht]; exact one_ne_zero))
    (Place.isSeparable_adjoin_of_ord_eq_one x v ht)

private theorem charZeroFrame [CharZero K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t ≠ 0) : ParameterFrame K t := by
  have tr := v.transcendental_of_ord_ne_zero ht
  have : CharZero (IntermediateField.adjoin K ({t} : Set F)) :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({t} : Set F)) F :=
    AlgebraicCurve.isAlgebraic_adjoin_of_transcendental x tr
  exact frame_of_separating tr inferInstance

end

theorem _root_.AlgebraicCurve.Place.D_ne_zero_of_ord_eq_one {K F : Type*} [Field K] [Field F]
  [Algebra K F] [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : AlgebraicCurve.Place K F) {t : F} (ht : v.ord t = 1) :
    KaehlerDifferential.D K F t ≠ 0 :=
  (uniformFrame x v ht).nonzero

theorem _root_.AlgebraicCurve.Place.D_ne_zero_of_ord_ne_zero {K F : Type*} [Field K] [Field F]
  [Algebra K F] [CharZero K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) {t : F} (ht : v.ord t ≠ 0) :
    KaehlerDifferential.D K F t ≠ 0 :=
  (charZeroFrame x v ht).nonzero

theorem _root_.AlgebraicCurve.Place.exists_eq_smul_D_of_ord_ne_zero {K F : Type*} [Field K] [Field
  F] [Algebra K F] [CharZero K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) {t : F} (ht : v.ord t ≠ 0) (ω : Ω[F⁄K]) :
    ∃ g : F, ω = g • KaehlerDifferential.D K F t :=
  ⟨Place.diffCoeff t ω, ((charZeroFrame x v ht).expand ω).symm⟩

theorem _root_.AlgebraicCurve.Place.diffCoeff_smul_D_eq {K F : Type*} [Field K] [Field F] [Algebra
  K F] [CharZero K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) {t : F} (ht : v.ord t ≠ 0) (g : F) :
    AlgebraicCurve.Place.diffCoeff t (g • KaehlerDifferential.D K F t) = g :=
  (charZeroFrame x v ht).recover g

theorem _root_.AlgebraicCurve.Place.diffCoeff_smul_D_eq_of_ord_eq_one {K F : Type*} [Field K]
  [Field F] [Algebra K F] [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : AlgebraicCurve.Place K F) {t : F} (ht : v.ord t = 1) (g : F) :
    AlgebraicCurve.Place.diffCoeff t (g • KaehlerDifferential.D K F t) = g :=
  (uniformFrame x v ht).recover g

theorem _root_.AlgebraicCurve.Place.diffCoeff_smul_D_of_ord_ne_zero {K F : Type*} [Field K] [Field
  F] [Algebra K F] [CharZero K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) {t : F} (ht : v.ord t ≠ 0) (ω : Ω[F⁄K]) :
    AlgebraicCurve.Place.diffCoeff t ω • KaehlerDifferential.D K F t = ω :=
  (charZeroFrame x v ht).expand ω

theorem _root_.AlgebraicCurve.Place.diffCoeff_smul_D_of_ord_eq_one {K F : Type*} [Field K] [Field
  F] [Algebra K F] [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : AlgebraicCurve.Place K F) {t : F} (ht : v.ord t = 1) (ω : Ω[F⁄K]) :
    AlgebraicCurve.Place.diffCoeff t ω • KaehlerDifferential.D K F t = ω :=
  (uniformFrame x v ht).expand ω

theorem _root_.AlgebraicCurve.Place.derivation_apply_eq_diffCoeff_D_mul
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) (δ : Derivation K F F) (f : F) :
    δ f = Place.diffCoeff t (KaehlerDifferential.D K F f) * δ t :=
  by
    have h := congrArg δ.liftKaehlerDifferential
      ((uniformFrame x v ht).expand (D K F f)).symm
    simpa only [map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using h

theorem _root_.AlgebraicCurve.Place.kaehlerD_ne_zero_of_ord_eq_one {K F : Type*} [Field K] [Field
  F] [Algebra K F] [PerfectField K] (x : F)
    [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F] (v : AlgebraicCurve.Place K
      F) {t : F} (ht : v.ord t = 1) :
    KaehlerDifferential.D K F t ≠ 0 :=
  (uniformFrame x v ht).nonzero
