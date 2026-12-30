/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.ConnectedTameBoundaryRamification
public import Nyll.SchemeTheory.Normalization.SemilinearNormalizationIndex
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSeparability
public import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Mathlib.Algebra.CharP.Invertible
import StacksFrontier.RingTheory.DiscreteValuationRing.EppRamificationTransport
import StacksFrontier.RingTheory.DiscreteValuationRing.EppUniverseDescent

/-!
# Actual tame cover monodromy supplies the place indices

The original boundary stalk is compared with its model place, and the original cover
function field with the compactification field. Their compatibility follows from the actual
open square. Integral-closure transport then applies the finite-tame criterion to the actual
place fiber center. Interior indices are one by the original etale map.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace SchemeTheory
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt

/-- A compatible change of the base ring and ambient field preserves tameness
at all maximal ideals of the integral closure. -/
theorem coprime_normalization_ramificationIdx_of_compatible
    {R R' S S' : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R' S']
    (eR : R ≃+* R') (eS : S ≃+* S')
    (h : (algebraMap R' S').comp eR.toRingHom = eS.toRingHom.comp (algebraMap R S))
    (p : ℕ)
    (htame : ∀ (q : Ideal (integralClosure R S)) [q.IsMaximal], p.Coprime (q.ramificationIdx R))
    (q' : Ideal (integralClosure R' S')) [q'.IsMaximal] :
    p.Coprime (q'.ramificationIdx R') := by
  let e := Stacks.EppTheorem.integralClosureRingEquivOfSquare eR eS
    (fun a ↦ (DFunLike.congr_fun h a).symm)
  let q := q'.comap e.toRingHom
  have : q.IsMaximal := Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
  have hcompat (a : R) : algebraMap R' (integralClosure R' S') (eR a) =
      e (algebraMap R (integralClosure R S) a) :=
    Subtype.ext (DFunLike.congr_fun h a)
  have hq : q.map e.toRingHom = q' :=
    Ideal.map_comap_of_surjective e.toRingHom e.surjective q'
  have hidx : q.ramificationIdx R = (q.map e.toRingHom).ramificationIdx R' :=
    Stacks.DiscreteValuationRing.EppLevelInduction.ramificationIdx_map eR e hcompat q
  rw [hq] at hidx
  exact hidx ▸ htame q

/-- The generic field source of an open immersion induces its original
function-field map. -/
theorem genericSource_open_eq_functionFieldMap
    {X U : Scheme} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] :
    let _ : IsDominant j :=
      ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
    let _ : IsDominant (U.fromSpecStalk (genericPoint U)) :=
      AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U
    (genericFieldSourceRingEquiv (L := U.functionField)
      (U.fromSpecStalk (genericPoint U) ≫ j)).toRingHom =
      j.denseFieldMap j.denseRange := by
  intro domJ domSource
  have hcat : CommRingCat.ofHom
      (genericFieldSourceRingEquiv (L := U.functionField)
      (U.fromSpecStalk (genericPoint U) ≫ j)).toRingHom =
        CommRingCat.ofHom (j.denseFieldMap j.denseRange) := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    exact (genericFieldSourceIso_hom_fromSpecStalk
      (U.fromSpecStalk (genericPoint U) ≫ j)).trans
        (Spec_functionFieldMap_fromSpecStalk j j.denseRange).symm
  exact congrArg CommRingCat.Hom.hom hcat

/-- A boundary place of an actual connected tame cover has index prime to the
positive characteristic. No ramification-index hypothesis is supplied. -/
theorem ramificationIndexAlong_coprime_of_isTame
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (W : FiniteEtale X) [IsConnected W] (htame : Tame.IsTame M.toBase j W)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (k : W.left ⟶ N.C) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (w : Place K E)
    (hw : w.restrictAlong (M.finiteCurveFieldMap N d hd hsurj)
      (M.finiteCurveFieldMap_integral N d hd hsurj) ∈ M.openBoundaryPlaces j) :
    p.Coprime (Place.ramificationIndexAlong (M.finiteCurveFieldMap N d hd hsurj) w) := by
  classical
  have hIntegral : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  have : IsIntegral ((Functor.id Scheme).obj W.left) := hIntegral
  have : IsIntegral ((Functor.fromPUnit X).obj W.right) := inferInstanceAs (IsIntegral X)
  let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let φ := M.finiteCurveFieldMap N d hd hsurj
  let : Algebra F E := algebraAlong φ
  have : IsScalarTower K F E := isScalarTower_along φ
  have : Algebra.IsIntegral F E :=
    isIntegral_along φ (M.finiteCurveFieldMap_integral N d hd hsurj)
  have : FiniteDimensional F E := M.finiteCurveFieldMap_finite N d hd hsurj
  have : Algebra.IsSeparable F E :=
    separableAlong_openCover_of_actual_square M N j W d hd hsurj k hsquare
  let v := w.restrict F
  let x := M.placeEquiv.symm v
  have hv : M.placeOfPoint x = v := M.placeEquiv.apply_symm_apply v
  have hx : x.val ∉ Set.range j := hw
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
  let A := M.C.presheaf.stalk x.val
  let : Algebra A X.functionField :=
    genericFieldSourceStalkAlgebra (L := X.functionField)
      (X.fromSpecStalk (genericPoint X) ≫ j) x.val
  let : Algebra A W.left.functionField :=
    ((algebraMap X.functionField W.left.functionField).comp
      (algebraMap A X.functionField)).toAlgebra
  have ht : ∀ (q : Ideal (integralClosure A W.left.functionField)) [q.IsMaximal],
      p.Coprime (q.ramificationIdx A) :=
    Tame.connected_original_boundary_ramification_coprime_of_isTame
      M.toBase j W htame x.val x.property hx p
  let eR := M.stalkValuationEquiv x
  let eY := N.ffEquiv.trans k.functionFieldRingEquivOfIsOpenImmersion
  have hfield (a : F) :
      algebraMap X.functionField W.left.functionField
          ((M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion) a) = eY (φ a) :=
    openCover_fieldMap_commutes M N j W d hd hsurj k hsquare a
  have hcompat :
      (algebraMap (M.placeOfPoint x).toValuationSubring E).comp eR.toRingHom =
        eY.symm.toRingHom.comp (algebraMap A W.left.functionField) := by
    ext a
    apply eY.injective
    change eY (algebraMap (M.placeOfPoint x).toValuationSubring E (eR a)) =
      eY (eY.symm (algebraMap A W.left.functionField a))
    rw [eY.apply_symm_apply]
    change eY (φ ((eR a : (M.placeOfPoint x).toValuationSubring) : F)) =
      algebraMap X.functionField W.left.functionField (algebraMap A X.functionField a)
    rw [← hfield, M.stalkValuationEquiv_coe]
    congr 1
    change j.functionFieldRingEquivOfIsOpenImmersion
        (M.ffEquiv (M.ffEquiv.symm (algebraMap A M.C.functionField a))) =
      genericFieldSourceRingEquiv (X.fromSpecStalk (genericPoint X) ≫ j)
        (algebraMap A M.C.functionField a)
    rw [M.ffEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun (genericSource_open_eq_functionFieldMap j)
      (algebraMap A M.C.functionField a)).symm
  have hrestrict : w.restrict F = M.placeOfPoint x := hv.symm
  let q := Place.fiberCenter E (M.placeOfPoint x) hrestrict
  have : q.asIdeal.IsMaximal := q.isMaximal
  have hcop := coprime_normalization_ramificationIdx_of_compatible
    eR eY.symm hcompat p ht q.asIdeal
  change p.Coprime (w.ramificationIndex F)
  rw [Place.ramificationIndex_eq_ramificationIdx_fiberCenter (M.placeOfPoint x) hrestrict]
  exact hcop

/-- Actual finite-tame monodromy supplies invertibility of every original place
index, in every characteristic, for the same compactified open square. -/
theorem isUnit_ramificationIndexAlong_of_isTame
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (W : FiniteEtale X) [IsConnected W] (htame : Tame.IsTame M.toBase j W)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (k : W.left ⟶ N.C) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j)
    (hb : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j)
    (w : Place K E) :
    IsUnit ((Place.ramificationIndexAlong (M.finiteCurveFieldMap N d hd hsurj) w : ℕ) : K) := by
  let φ := M.finiteCurveFieldMap N d hd hsurj
  let hφ := M.finiteCurveFieldMap_integral N d hd hsurj
  rcases CharP.exists' K with hzero | ⟨p, hp, hchar⟩
  · let : CharZero K := hzero
    let : Algebra F E := algebraAlong φ
    have : IsScalarTower K F E := isScalarTower_along φ
    have : Algebra.IsIntegral F E := isIntegral_along φ hφ
    have hpos : 0 < Place.ramificationIndexAlong φ w := w.ramificationIndex_pos (F := F)
    have hcast : ((Place.ramificationIndexAlong φ w : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr hpos.ne'
    exact isUnit_iff_ne_zero.mpr hcast
  · let : Fact p.Prime := hp
    let : CharP K p := hchar
    have hp' : p.Prime := Fact.out
    by_cases hw : w.restrictAlong φ hφ ∈ M.openBoundaryPlaces j
    · exact (CharP.isUnit_natCast_iff hp').mpr (hp'.coprime_iff_not_dvd.mp
        (ramificationIndexAlong_coprime_of_isTame M N j W htame d hd hsurj k hsquare p w hw))
    · have : IsFiniteEtale W.hom := W.prop
      have : Etale (k ≫ d) := by rw [hsquare]; infer_instance
      have hnot : w ∉ N.openBoundaryPlaces k := by
        rw [M.openBoundaryPlaces_eq_restrict_preimage N d hd hsurj j k hb]
        exact hw
      rw [M.finiteCurveFieldMap_unramified_on_open N d hd hsurj k w hnot, Nat.cast_one]
      exact isUnit_one

end EtaleFundamentalGroups
