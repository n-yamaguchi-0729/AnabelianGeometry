/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.TameOpenPlaceIndices
public import Nyll.EtaleFundamentalGroups.Inertia.Tame.TamePGroupBoundaryEtale
public import Nyll.AlgebraicCurves.Models.Ramification.PerfectCurveEtaleOfRamification
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PerfectOpenCoverSquare
public import Nyll.EtaleFundamentalGroups.Normalization.IntegralClosure.BaseRingEquiv
public import Nyll.AlgebraicCurves.Models.FunctionFields.FiniteFlatHomAlgHom
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSquareBoundary
public import Mathlib.NumberTheory.RamificationInertia.Unramified

/-!
# Actual tame characteristic-primary covers extend etale

The actual boundary-stalk normalization is etale by finite tame monodromy and the p-group
hypothesis. The existing actual stalk/place comparison from `TameOpenPlaceIndices` is reused
verbatim, then native simultaneous base and ambient equivalences carry etaleness to the
place normalization. Interior indices are one by the original etale open cover. The
perfect-field curve criterion proves etaleness of the same finite compactification map.

Flatness and finite presentation are supplied by the native finite model map and its
uniqueness at the original generic point. Neither unramifiedness nor a lift to a proper
cover is an input.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace SchemeTheory
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
attribute [local instance] Place.instIsDedekindDomainIntegralClosureAt

local instance primaryModelOpenDominant {X U : Scheme} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] : IsDominant j :=
  ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩

private theorem genericSource_open_eq_functionFieldMap
    {X U : Scheme} [IsIntegral X] [IsIntegral U]
    (j : U ⟶ X) [IsOpenImmersion j] :
    let _ : IsDominant j :=
      ⟨j.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace j⟩
    let _ : IsDominant (U.fromSpecStalk (genericPoint U)) := Tame.genericSourceDominant U
    (genericFieldSourceRingEquiv (L := U.functionField)
      (U.fromSpecStalk (genericPoint U) ≫ j)).toRingHom =
      j.functionFieldMap j.denseRange := by
  intro domJ domSource
  have hcat : CommRingCat.ofHom
      (genericFieldSourceRingEquiv (L := U.functionField)
      (U.fromSpecStalk (genericPoint U) ≫ j)).toRingHom =
        CommRingCat.ofHom (j.functionFieldMap j.denseRange) := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk (genericPoint X))).mp
    exact (genericFieldSourceIso_hom_fromSpecStalk
      (U.fromSpecStalk (genericPoint U) ≫ j)).trans
        (Spec_functionFieldMap_fromSpecStalk j j.denseRange).symm
  exact congrArg CommRingCat.Hom.hom hcat

/-- A boundary place of an actual tame Galois p-group cover in characteristic p
has index one, by the proved local etaleness criterion. -/
theorem ramificationIndexAlong_eq_one_of_isTame_isPGroup_boundary
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (W : FiniteEtale X) [IsGalois W] (htame : Tame.IsTame M.toBase j W)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (k : W.left ⟶ N.C) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hP : IsPGroup p (Aut W))
    (w : Place K E)
    (hw : w.restrictAlong (M.finiteCurveFieldMap N d hd hsurj)
      (M.finiteCurveFieldMap_integral N d hd hsurj) ∈ M.openBoundaryPlaces j) :
    Place.ramificationIndexAlong (M.finiteCurveFieldMap N d hd hsurj) w = 1 := by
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
  let A := M.C.presheaf.stalk x.val
  let : Algebra A X.functionField :=
    genericFieldSourceStalkAlgebra (L := X.functionField)
      (X.fromSpecStalk (genericPoint X) ≫ j) x.val
  let : Algebra A W.left.functionField :=
    ((algebraMap X.functionField W.left.functionField).comp
      (algebraMap A X.functionField)).toAlgebra
  have ht : Algebra.Etale A (integralClosure A W.left.functionField) :=
    Tame.original_boundary_normalization_etale_of_isTame_isPGroup
      M.toBase j W htame x.val x.property hx p hP
  let eR := M.stalkValuationEquiv x
  let eY := N.ffEquiv.trans k.functionFieldRingEquivOfIsOpenImmersion
  have hfield (a : F) :
      algebraMap X.functionField W.left.functionField
          ((M.ffEquiv.trans j.functionFieldRingEquivOfIsOpenImmersion) a) = eY (φ a) := by
    let hj : DenseRange j := j.denseRange
    let hk : DenseRange k := k.denseRange
    let hf : DenseRange W.hom := finiteEtale_hom_denseRange_of_isConnected W
    have hcomp : (k.functionFieldMap hk).comp (d.functionFieldMap hsurj.denseRange) =
        (W.hom.functionFieldMap hf).comp (j.functionFieldMap hj) := by
      rw [functionFieldMap_comp_of_dense d hsurj.denseRange k hk,
        functionFieldMap_comp_of_dense (X := M.C) (Y := X) (Z := W.left) j hj W.hom hf]
      congr 1
    change W.hom.functionFieldMap hf (j.functionFieldMap hj (M.ffEquiv a)) =
      k.functionFieldMap hk (N.ffEquiv (φ a))
    rw [finiteCurveFieldMap_eq_actual_functionFieldMap M N d hd hsurj a]
    exact (DFunLike.congr_fun hcomp (M.ffEquiv a)).symm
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
  have hcompat' : eY.toRingHom.comp
      (algebraMap (M.placeOfPoint x).toValuationSubring E) =
        (algebraMap A W.left.functionField).comp eR.symm.toRingHom := by
    ext a
    have h := congrArg eY (DFunLike.congr_fun hcompat (eR.symm a))
    change eY (algebraMap (M.placeOfPoint x).toValuationSubring E (eR (eR.symm a))) =
      eY (eY.symm (algebraMap A W.left.functionField (eR.symm a))) at h
    change eY (algebraMap (M.placeOfPoint x).toValuationSubring E a) =
      algebraMap A W.left.functionField (eR.symm a)
    simpa only [eR.apply_symm_apply, eY.apply_symm_apply] using h
  have hEtale : Algebra.Etale (M.placeOfPoint x).toValuationSubring
      (Place.integralClosureAt E (M.placeOfPoint x)) :=
    integralClosure_etale_of_baseAndAmbientEquiv eR.symm eY hcompat' ht
  have hrestrict : w.restrict F = M.placeOfPoint x := hv.symm
  let q := Place.fiberCenter E (M.placeOfPoint x) hrestrict
  have : q.asIdeal.IsPrime := q.isPrime
  have : q.asIdeal.LiesOver (IsLocalRing.maximalIdeal (M.placeOfPoint x).toValuationSubring) :=
    Place.fiberCenter_liesOver hrestrict
  change w.ramificationIndex F = 1
  rw [Place.ramificationIndex_eq_ramificationIdx_fiberCenter (M.placeOfPoint x) hrestrict,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (Place.maximalIdeal_ne_bot _)]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

/-- Every place index of the original compactification of a tame p-group
cover in characteristic p is one. -/
theorem ramificationIndexAlong_eq_one_of_isTame_isPGroup
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (W : FiniteEtale X) [IsGalois W] (htame : Tame.IsTame M.toBase j W)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (k : W.left ⟶ N.C) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j)
    (hb : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hP : IsPGroup p (Aut W))
    (w : Place K E) :
    Place.ramificationIndexAlong (M.finiteCurveFieldMap N d hd hsurj) w = 1 := by
  let φ := M.finiteCurveFieldMap N d hd hsurj
  let hφ := M.finiteCurveFieldMap_integral N d hd hsurj
  by_cases hw : w.restrictAlong φ hφ ∈ M.openBoundaryPlaces j
  · exact ramificationIndexAlong_eq_one_of_isTame_isPGroup_boundary
      M N j W htame d hd hsurj k hsquare p hP w hw
  · have : IsFiniteEtale W.hom := W.prop
    have : Etale (k ≫ d) := by rw [hsquare]; infer_instance
    have hnot : w ∉ N.openBoundaryPlaces k := by
      rw [M.openBoundaryPlaces_eq_restrict_preimage N d hd hsurj j k hb]
      exact hw
    exact M.finiteCurveFieldMap_unramified_on_open N d hd hsurj k w hnot

/-- The original finite compactification map of an actual tame Galois
p-group cover in characteristic p is etale, without an index assumption. -/
theorem compactification_etale_of_isTame_isPGroup
    {K F E : Type} [Field K] [IsAlgClosed K]
    [Field F] [Field E] [Algebra K F] [Algebra K E]
    (M : CurveModel K F) (N : CurveModel K E)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (W : FiniteEtale X) [IsGalois W] (htame : Tame.IsTame M.toBase j W)
    (d : N.C ⟶ M.C) (hd : d ≫ M.toBase = N.toBase)
    [IsFinite d] (hsurj : Function.Surjective d)
    (k : W.left ⟶ N.C) [IsOpenImmersion k]
    (hsquare : k ≫ d = W.hom ≫ j)
    (hb : ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hP : IsPGroup p (Aut W)) : Etale d := by
  let φ := M.finiteCurveFieldMap N d hd hsurj
  let hφ := M.finiteCurveFieldMap_integral N d hd hsurj
  let : Algebra F E := algebraAlong φ
  have : IsScalarTower K F E := isScalarTower_along φ
  have : FiniteDimensional F E := M.finiteCurveFieldMap_finite N d hd hsurj
  have : Algebra.IsSeparable F E :=
    separableAlong_openCover_of_actual_square M N j W d hd hsurj k hsquare
  obtain ⟨d', _, _, hflat, hlfp, _, hgeneric, _, huniq⟩ :=
    M.exists_finite_flat_hom_of_algHom N φ hφ (M.finiteCurveFieldMap_finite N d hd hsurj)
  have hdd' : d = d' := huniq d ((M.finiteCurveFieldMap_generic N d hd hsurj).trans
    hgeneric.symm)
  have : Flat d := hdd'.symm ▸ hflat
  have : LocallyOfFinitePresentation d := hdd'.symm ▸ hlfp
  exact M.finiteFlat_etale_of_ramificationIndex_eq_one_of_perfectField N d
    (M.finiteCurveFieldMap_generic N d hd hsurj)
    (ramificationIndexAlong_eq_one_of_isTame_isPGroup
      M N j W htame d hd hsurj k hsquare hb p hP)

/-- Every actual tame characteristic-primary Galois cover has an actual
finite etale compactification with its original open cover and exact boundary. -/
theorem exists_etale_compactification_of_isTame_isPGroup
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (W : FiniteEtale X) [IsGalois W] (htame : Tame.IsTame M.toBase j W)
    (p : ℕ) [Fact p.Prime] [CharP K p] (hP : IsPGroup p (Aut W)) :
    let _ : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let cW : W.left ⟶ Spec (.of K) := W.hom ≫ j ≫ M.toBase
    let _ : Algebra K W.left.functionField := (baseToFunctionField cW).toAlgebra
    ∃ (N : CurveModel K W.left.functionField)
      (d : N.C ⟶ M.C) (k : W.left ⟶ N.C),
      d ≫ M.toBase = N.toBase ∧ IsFiniteEtale d ∧ IsOpenImmersion k ∧
      k ≫ d = W.hom ≫ j ∧
      ∀ y : N.C, y ∉ Set.range k ↔ d y ∉ Set.range j := by
  intro hIntegral cW algW
  have : IsIntegral ((Functor.id Scheme).obj W.left) := hIntegral
  have : IsIntegral ((Functor.fromPUnit X).obj W.right) := inferInstanceAs (IsIntegral X)
  obtain ⟨N, d, k, hd, hfinite, hk, hsquare, hb⟩ :=
    exists_open_cover_curveModel_square_boundary_of_perfectField M j W
  have : IsOpenImmersion k := hk
  have : IsFinite d := hfinite
  have : IsFiniteEtale W.hom := W.prop
  have : Surjective W.hom := IsFiniteEtale.surjective W.hom
  have hsurj : Function.Surjective d :=
    surjective_finite_extension_of_open_square j W.hom W.hom.surjective k d hsquare
  have : Etale d := compactification_etale_of_isTame_isPGroup
    M N j W htame d hd hsurj k hsquare hb p hP
  exact ⟨N, d, k, hd, ⟨⟩, hk, hsquare, hb⟩

end EtaleFundamentalGroups
