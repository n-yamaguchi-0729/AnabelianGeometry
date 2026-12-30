module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Models.FunctionFields.OpenPairFunctionField
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaCoverChart
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSeparability

/-! # The literal boundary-place model of a geometric top cover -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

private def literalOpenPairModelWithAlgebra
    {K : Type} [Field K] {N Z : Scheme} [IsIntegral N] [IsIntegral Z]
    [Algebra K Z.functionField] (n : N ⟶ Spec (.of K)) [IsProper n]
    [SmoothOfRelativeDimension 1 n] (i : Z ⟶ N) [IsOpenImmersion i]
    (hcoeff : baseToFunctionField (i ≫ n) = algebraMap K Z.functionField) :
    CurveModel K Z.functionField := by
  let : Algebra K N.functionField := (baseToFunctionField n).toAlgebra
  let e : N.functionField ≃ₐ[K] Z.functionField :=
    AlgEquiv.ofCommutes i.functionFieldRingEquivOfIsOpenImmersion
      fun a =>
        (Scheme.Hom.functionFieldMap_baseToFunctionField n i
          (Scheme.Hom.denseRange_of_isOpenImmersion i) a).trans
          (DFunLike.congr_fun hcoeff a)
  exact (literalCurveModel n).reparametrizeField e

/-- The top compactification uses the original cover's function field over
the composed constant algebra. Its cusp places are exactly the places over
the boundary of the original geometric open pair. -/
theorem exists_literalTopBoundaryModel
    {K : Type} [Field K] [IsAlgClosed K]
    {C X N : Scheme} [IsIntegral C] [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X] [IsIntegral N]
    (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (j : X ⟶ C) [IsOpenImmersion j]
    (Y : FiniteEtale X) (hY : IsGalois Y)
    (n : N ⟶ Spec (.of K)) [IsProper n] [SmoothOfRelativeDimension 1 n]
    (i : Y.left ⟶ N) [IsOpenImmersion i] (d : N ⟶ C) [IsFinite d]
    (hd : d ≫ c = n) (hsq : i ≫ d = Y.hom ≫ j)
    (hb : ∀ z : N, z ∉ Set.range i ↔ d z ∉ Set.range j) :
    let : IsGalois Y := hY
    let : IsIntegral Y.left := isIntegral_left_of_isConnected_finiteEtale Y
    let F := X.functionField
    let L := Y.left.functionField
    let : Algebra F L := finiteEtaleFunctionFieldAlgebra Y
    let : FiniteDimensional F L := finiteDimensional_functionField_of_finiteEtale_isConnected Y
    let : _root_.IsGalois F L := isGalois_functionField_of_isGalois_finiteEtale Y hY
    let : Algebra K F := (baseToFunctionField (j ≫ c)).toAlgebra
    let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
    let : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq' rfl
    let M := literalOpenPairModel c j
    let jM : X ⟶ M.C := j
    let S := M.openBoundaryPlaces jM
    S.Nonempty →
    ∃ (P : CurveModel K L) (e : P.C ≅ N) (iP : Y.left ⟶ P.C),
      IsCurveOver K L ∧ Algebra.EssFiniteType K L ∧
      e.hom ≫ n = P.toBase ∧ iP ≫ e.hom = i ∧ IsOpenImmersion iP ∧
      ∃ hP : DenseRange iP,
        (∀ z : L, iP.denseFieldMap hP (P.ffEquiv z) = z) ∧
        P.openBoundaryPlaces iP = {v : Place K L | v.restrict F ∈ S} ∧
        Finite (Place.galoisPlacePreimage (L := L) S) ∧ Nonempty (P.openBoundaryPlaces iP) := by
  intro galois integral F L algFL dimFL galFL algKF algKL tower M jM S hS
  let : IsIntegral ((Functor.id Scheme).obj Y.left) := integral
  let : IsIntegral ((Functor.fromPUnit X).obj Y.right) := inferInstanceAs (IsIntegral X)
  let hf : DenseRange Y.hom := finiteEtale_hom_denseRange_of_isConnected Y
  let hj := Scheme.Hom.denseRange_of_isOpenImmersion j
  let hi := Scheme.Hom.denseRange_of_isOpenImmersion i
  have hcoeff : baseToFunctionField (i ≫ n) = algebraMap K L := by
    have hcomp : i ≫ n = Y.hom ≫ j ≫ c := by rw [← hd, ← Category.assoc, hsq, Category.assoc]
    rw [hcomp]
    ext a
    exact (Scheme.Hom.functionFieldMap_baseToFunctionField (j ≫ c) Y.hom hf a).symm
  let P := literalOpenPairModelWithAlgebra n i hcoeff
  let iP : Y.left ⟶ P.C := i
  let dP : P.C ⟶ M.C := d
  have hdP : dP ≫ M.toBase = P.toBase := hd
  have hsqP : iP ≫ dP = Y.hom ≫ jM := hsq
  have hbP : ∀ z : P.C, z ∉ Set.range iP ↔ dP z ∉ Set.range jM := hb
  let : IsOpenImmersion jM := inferInstanceAs (IsOpenImmersion j)
  let : IsOpenImmersion iP := inferInstanceAs (IsOpenImmersion i)
  let : IsFinite dP := inferInstanceAs (IsFinite d)
  have hdense : DenseRange d := by
    have h : DenseRange (i ≫ d) := by
      rw [hsq]
      exact hj.comp hf j.continuous
    exact h.mono (Set.range_comp_subset_range i d)
  have hsurj : Function.Surjective dP := by
    have hclosed : IsClosed (Set.range d) := by
      rw [← Set.image_univ]
      exact d.isClosedMap _ isClosed_univ
    exact Set.range_eq_univ.mp
      (hclosed.closure_eq.symm.trans (denseRange_iff_closure_range.mp hdense))
  have hM (z : F) : jM.denseFieldMap hj (M.ffEquiv z) = z := by
    change j.functionFieldRingEquivOfIsOpenImmersion
      (j.functionFieldRingEquivOfIsOpenImmersion.symm z) = z
    exact j.functionFieldRingEquivOfIsOpenImmersion.apply_symm_apply z
  have hP (z : L) : iP.denseFieldMap hi (P.ffEquiv z) = z := by
    change i.functionFieldRingEquivOfIsOpenImmersion
      (i.functionFieldRingEquivOfIsOpenImmersion.symm z) = z
    exact i.functionFieldRingEquivOfIsOpenImmersion.apply_symm_apply z
  have hF : algebraMap F F = (jM.denseFieldMap hj).comp M.ffEquiv.toRingHom := by
    ext z
    exact (hM z).symm
  have hL : algebraMap L L = (iP.denseFieldMap hi).comp P.ffEquiv.toRingHom := by
    ext z
    exact (hP z).symm
  let φ := M.finiteCurveFieldMap P dP hdP hsurj
  let hφ := M.finiteCurveFieldMap_integral P dP hdP hsurj
  have hφeq : φ.toRingHom = algebraMap F L :=
    finiteCurveFieldMap_eq_of_literal_open_square M P dP hdP hsurj
      jM iP Y.hom hj hi hf hsqP hF hL
  have hr (v : Place K L) : v.restrictAlong φ hφ = v.restrict F := by
    apply Place.ext
    ext a
    change φ.toRingHom a ∈ v.toValuationSubring ↔ algebraMap F L a ∈ v.toValuationSubring
    rw [hφeq]
  have hboundary : P.openBoundaryPlaces iP = {v : Place K L | v.restrict F ∈ S} := by
    rw [M.openBoundaryPlaces_eq_restrict_preimage P dP hdP hsurj jM iP hbP]
    ext v
    change v.restrictAlong φ hφ ∈ S ↔ v.restrict F ∈ S
    rw [hr]
  let : Finite (P.openBoundaryPlaces iP) := (P.openBoundaryPlaces_finite iP).to_subtype
  have hpre : Finite (Place.galoisPlacePreimage (L := L) S) :=
    Finite.of_equiv _ (Set.equivOfEq hboundary)
  have hne := openBoundary_nonempty_of_finiteEtale_square M P jM Y dP hdP hsurj iP hsqP hbP hS
  have hcurve : IsCurveOver K L :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      P.toBase P.ffEquiv P.ffEquiv_algebraMap
  have hft : Algebra.EssFiniteType K L := by
    let : Algebra K P.C.functionField := P.functionFieldAlgebra
    exact (Algebra.EssFiniteType.iff_of_algEquiv P.ffAlgEquiv).mpr
      (essFiniteType_functionField P.toBase)
  exact ⟨P, Iso.refl N, iP, hcurve, hft, Category.id_comp _, Category.comp_id _,
    inferInstance, hi, hP, hboundary, hpre, hne.to_subtype⟩

end EtaleFundamentalGroups
