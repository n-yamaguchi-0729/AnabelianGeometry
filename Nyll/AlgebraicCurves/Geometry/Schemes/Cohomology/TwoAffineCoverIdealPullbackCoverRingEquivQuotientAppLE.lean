/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Util.WithWeakNamespace
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverStageBaseChangeIsosStructureSheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
import Nyll.SchemeTheory.Affine.ClosedBaseChangeSections
import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange

/-! # Square-zero affine charts

For a cartesian square over a quotient map the chart ideal is the
kernel of the actual map of sections. Its nilpotence order is bounded
by the order of the ideal on the base.
-/

public section

open CategoryTheory
universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem chart_quotient {B : Type u} [CommRing B] {I : Ideal B} {n : ℕ} (nil : I ^ n = ⊥)
    {X Y : Scheme.{u}} {p : X ⟶ Spec (.of B)} {q : Y ⟶ Spec (.of (B ⧸ I))}
    {g : Y ⟶ X} (sq : IsPullback g q p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))
    {U : X.Opens} {V : Y.Opens} (aff : IsAffineOpen U) (eq : g ⁻¹ᵁ U = V) :
    ∃ J : Ideal Γ(X, U), J ^ n = ⊥ ∧ ∃ e : Γ(X, U) ⧸ J ≃+* Γ(Y, V),
      ∀ x, e (Ideal.Quotient.mk J x) = (g.appLE U V eq.ge).hom x := by
  subst V
  let φ := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have surj : Function.Surjective φ.hom := Ideal.Quotient.mk_surjective
  have onto : Function.Surjective (g.app U).hom :=
    p.surjective_app_of_closed_baseChange q g φ sq surj U aff
  refine ⟨RingHom.ker (g.app U).hom, ?_, RingHom.quotientKerEquivOfSurjective onto, ?_⟩
  · have ker : RingHom.ker φ.hom = I := Ideal.mk_ker
    rw [p.ker_app_of_closed_baseChange q g φ sq surj U aff, ker, ← Ideal.map_pow, nil,
      Ideal.map_bot]
  · rw [Scheme.Hom.appLE_eq_app]
    exact RingHom.quotientKerEquivOfSurjective_apply_mk onto

theorem exists_ideal_pullback_cover_ringEquiv_quotient_appLE_of_squareZero
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B) (hI : I ^ 2 = ⊥) :
    let 𝒱B := 𝒱.pullback c B
    let cB := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R B)
    let 𝒱BI := 𝒱.pullback c (B ⧸ I)
    let cBI := Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R (B ⧸ I))
    let σst := RelPicard.baseChangeSnd c (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R B
        (B ⧸ I)))
    ∃ (J0 : Ideal (𝒱B.cover cB).A0) (J1 : Ideal (𝒱B.cover cB).A1)
      (J01 : Ideal (𝒱B.cover cB).A01),
      J0 ^ 2 = ⊥ ∧ J1 ^ 2 = ⊥ ∧ J01 ^ 2 = ⊥ ∧
      ∃ (φ0 : (𝒱B.cover cB).A0 ⧸ J0 ≃+* (𝒱BI.cover cBI).A0)
        (φ1 : (𝒱B.cover cB).A1 ⧸ J1 ≃+* (𝒱BI.cover cBI).A1)
        (φ01 : (𝒱B.cover cB).A01 ⧸ J01 ≃+* (𝒱BI.cover cBI).A01),
        (∀ a, φ01 ((Ideal.Quotient.mk J01) ((𝒱B.cover cB).ρ0 a)) =
          (𝒱BI.cover cBI).ρ0 (φ0 ((Ideal.Quotient.mk J0) a))) ∧
        (∀ a, φ01 ((Ideal.Quotient.mk J01) ((𝒱B.cover cB).ρ1 a)) =
          (𝒱BI.cover cBI).ρ1 (φ1 ((Ideal.Quotient.mk J1) a))) ∧
        (∀ a, φ0 ((Ideal.Quotient.mk J0) a) =
          (σst.appLE 𝒱B.U0 𝒱BI.U0
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U0 𝒱 c
              (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a) ∧
        (∀ a, φ1 ((Ideal.Quotient.mk J1) a) =
          (σst.appLE 𝒱B.U1 𝒱BI.U1
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_U1 𝒱 c
              (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a) ∧
        (∀ a, φ01 ((Ideal.Quotient.mk J01) a) =
          (σst.appLE (𝒱B.U0 ⊓ 𝒱B.U1) (𝒱BI.U0 ⊓ 𝒱BI.U1)
            (Scheme.TwoAffineOpenCover.baseChangeSnd_preimage_inf 𝒱 c
              (RelPicard.LFP.stageHom R (IsScalarTower.toAlgHom R B (B ⧸ I)))).ge).hom a) := by
  intro 𝒱B cB 𝒱BI cBI σst
  let α := IsScalarTower.toAlgHom R B (B ⧸ I)
  let τ := RelPicard.LFP.stageHom R α
  have square : IsPullback σst cBI cB (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
    RelPicard.isPullback_baseChangeSnd c τ
  obtain ⟨L, lnil, l, hl⟩ := chart_quotient hI square 𝒱B.isAffineOpen_U0
    (baseChangeSnd_preimage_U0 𝒱 c τ)
  obtain ⟨D, dnil, d, hd⟩ := chart_quotient hI square 𝒱B.isAffineOpen_U1
    (baseChangeSnd_preimage_U1 𝒱 c τ)
  obtain ⟨W, wnil, w, hw⟩ := chart_quotient hI square 𝒱B.isAffineOpen_inf
    (baseChangeSnd_preimage_inf 𝒱 c τ)
  refine ⟨L, D, W, lnil, dnil, wnil, l, d, w, ?_, ?_, hl, hd, hw⟩
  · intro a
    erw [hw, hl]
    exact (HomOver.stage 𝒱 c α).map01_ρ0 a
  · intro a
    erw [hw, hd]
    exact (HomOver.stage 𝒱 c α).map01_ρ1 a

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
