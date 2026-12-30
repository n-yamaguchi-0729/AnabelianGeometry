/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianActionDescent
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusOriginalBase
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AllGenusAbelianIsoUniqueness
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.SelectedMarkingAbelianCoefficientAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianActionTransport

/-! # Uniqueness from the full abelian action of the literal geometric curve -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian TopologicalSpace
open AnabelianGeometry.FiniteField AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.WeightFiltration
open EtaleFundamentalGroups.Tame
open AlgebraicGeometry.Scheme.TwoAffineOpenCover (specMap)

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The full geometric abelian action determines a linear isomorphism of
the literal geometric scalar extension of an affine hyperbolic curve. -/
theorem coefficientSchemeIso_eq_of_geometricAbelianAction_eq_of_affineHyperbolic
    {k K Ω Λ : Type} [Field k] [Field K] [Algebra k K] [CharZero K] [IsAlgClosed K]
    [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    {C X Y : Scheme} [IsIntegral C] [IsAffine X] (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : X ⟶ C) [IsOpenImmersion j] (g : Y ⟶ Spec (.of K)) :
    let f := j ≫ c
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    ∀ [IsIntegral U] [CompactSpace U] [ConnectedSpace Y],
    have _ : IrreducibleSpace U := @irreducibleSpace_of_isIntegral U inferInstance
    ∀ [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω],
    let x := U.genericExtensionMorphism Ω
    ∀ (y : Spec (.of Λ) ⟶ Y) (I J : U ≅ Y)
      (_hI : I.hom ≫ g = pullback.fst b f)
      (_hJ : J.hom ≫ g = pullback.fst b f)
      (tI : fiber (x ≫ I.hom) ≅ fiber y) (tJ : fiber (x ≫ J.hom) ≅ fiber y),
      (0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
        (Nat.card (GeometricBoundaryPoint k K c j) : ℤ)) →
      geometricAbelianMap x y I.hom tI = geometricAbelianMap x y J.hom tJ → I = J := by
  intro f b U hU hCompact hV hSpaceU hA hSep x y I J hI hJ tI tJ hHyper hmaps
  let Cbar := pullback b c
  let cbar := pullback.fst b c
  let jbar := coefficientModelMap b c j
  let : IsIntegral Cbar :=
    GeometricallyIntegral.geometrically_isIntegral (f := c) b (pullback.snd b c) cbar
      (IsPullback.of_hasPullback b c).flip
  let : IsProper cbar := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback b c).flip inferInstance
  let : SmoothOfRelativeDimension 1 cbar :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback b c).flip inferInstance
  let hOpen : IsOpenImmersion jbar :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback b c j).flip inferInstance
  let : Algebra K Cbar.functionField := (baseToFunctionField cbar).toAlgebra
  let M : CurveModel K Cbar.functionField := CurveModel.ofSmoothProperCurve cbar
  have hj : DenseRange jbar :=
    jbar.isOpenEmbedding.isOpenMap.denseRange_of_isPreirreducibleSpace jbar
  have hb : jbar ≫ M.toBase = pullback.fst b f := pullback.lift_fst _ _ _
  let e := jbar.functionFieldRingEquivOfIsOpenImmersion
  let : Algebra Cbar.functionField U.functionField := e.toRingHom.toAlgebra
  have heField : algebraMap Cbar.functionField U.functionField =
      (jbar.denseFieldMap hj).comp M.ffEquiv.toRingHom := rfl
  let : Algebra Cbar.functionField Ω :=
    ((algebraMap U.functionField Ω).comp e.toRingHom).toAlgebra
  let : IsScalarTower Cbar.functionField U.functionField Ω :=
    IsScalarTower.of_algebraMap_eq' rfl
  have heΩ : (algebraMap Cbar.functionField Ω).comp e.symm.toRingHom =
      (RingEquiv.refl Ω).toRingHom.comp (algebraMap U.functionField Ω) := by
    apply RingHom.ext
    intro a
    change algebraMap U.functionField Ω (e (e.symm a)) = algebraMap U.functionField Ω a
    rw [e.apply_symm_apply]
  let : Algebra.IsSeparable Cbar.functionField Ω :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl Ω) heΩ
  let : IsSepClosure Cbar.functionField Ω := ⟨inferInstance, inferInstance⟩
  let : Algebra K Ω :=
    ((algebraMap Cbar.functionField Ω).comp (algebraMap K Cbar.functionField)).toAlgebra
  let : IsScalarTower K Cbar.functionField Ω := IsScalarTower.of_algebraMap_eq' rfl
  let (v : M.openBoundaryPlaces jbar) : Algebra v.val.toValuationSubring Ω :=
    Algebra.ofSubsemiring v.val.toValuationSubring
  let (v : M.openBoundaryPlaces jbar) :
      IsScalarTower v.val.toValuationSubring Cbar.functionField Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let (v : M.openBoundaryPlaces jbar) : IsScalarTower K v.val.toValuationSubring Ω := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change algebraMap K Ω a =
      algebraMap Cbar.functionField Ω (algebraMap K Cbar.functionField a)
    exact IsScalarTower.algebraMap_apply K Cbar.functionField Ω a
  choose Q hQ using fun v : M.openBoundaryPlaces jbar => by
    let : Nontrivial (normalizationCommAlgCat v.val.toValuationSubring Ω) :=
      (inferInstance : Nontrivial (integralClosure v.val.toValuationSubring Ω))
    exact Ideal.exists_maximal (normalizationCommAlgCat v.val.toValuationSubring Ω)
  let (v : M.openBoundaryPlaces jbar) : (Q v).IsMaximal := hQ v
  let : GeometricallyIntegral cbar :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      (IsPullback.of_hasPullback b c).flip inferInstance
  let : GeometricallyIntegral M.toBase := inferInstanceAs (GeometricallyIntegral cbar)
  let : IsCurveOver K Cbar.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cbar
      (RingEquiv.refl _) (fun _ => rfl)
  let hOpenModel : IsOpenImmersion (show U ⟶ M.C from jbar) := hOpen
  let : IsAffine U := inferInstanceAs (IsAffine (pullback b f : Scheme))
  let : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
  have hBound := openBoundary_card_pos_of_isAffine M jbar
  let : Nonempty (M.openBoundaryPlaces jbar) := Nat.card_pos_iff.mp hBound |>.1
  have hCard : Nat.card (GeometricBoundaryPoint k K c j) =
      Nat.card (M.openBoundaryPlaces jbar) :=
    Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k K c j)
  have hGen :
      SmoothProperCurve.geometricGenus K M.toBase = SmoothProperCurve.geometricGenus k c := by
    exact (geometricGenus_eq_nativeFunctionField K cbar).trans
      (geometricGenus_eq_genusFF_coefficientPullback k K c).symm
  have hNum : 0 < 2 * (SmoothProperCurve.geometricGenus K M.toBase : ℤ) +
      (Nat.card (M.openBoundaryPlaces jbar) : ℤ) - 2 := by
    rw [hGen, ← hCard]
    omega
  let : Algebra K U.functionField :=
    (e.toRingHom.comp (algebraMap K Cbar.functionField)).toAlgebra
  let : CharZero U.functionField :=
    Algebra.charZero_of_charZero (R := K) (A := U.functionField)
  let : IsAlgClosure U.functionField Ω := inferInstance
  have hI' : I.hom ≫ g = jbar ≫ M.toBase := hI.trans hb.symm
  have hJ' : J.hom ≫ g = jbar ≫ M.toBase := hJ.trans hb.symm
  let z := x ≫ I.hom
  obtain ⟨tz⟩ := nonempty_fiber_iso y z
  have hEq : geometricAbelianMap x z I.hom (tI ≪≫ tz) =
      geometricAbelianMap x z J.hom (tJ ≪≫ tz) := by
    rw [geometricAbelianMap_changeTarget, geometricAbelianMap_changeTarget, hmaps]
  exact openCurveIso_eq_of_fullAbelianAction_eq_of_affineHyperbolic M jbar hj heField Q
    hNum (g) z I J hI' hJ' (tI ≪≫ tz) (tJ ≪≫ tz) hEq

/-- On an affine hyperbolic source, a linear geometric isomorphism realizing
a Galois-equivariant full abelian action itself commutes with the Galois action. -/
theorem affineGeometricIso_commutesWithCoefficients
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    [CharZero K] [IsAlgClosed K] {C X Y : Scheme}
    [IsIntegral C] [IsIntegral X] [IsIntegral Y] [IsAffine X]
    [CompactSpace X] [CompactSpace Y] [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j] (g : Y ⟶ Spec (.of k)) :
    let f := j ≫ c
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    ∀ [IsIntegral U] [IsIntegral V]
      (M : TameGenericMarking k K f) (N : TameGenericMarking k K g),
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra U.functionField Ω := M.fieldAlgebra
    let _ : Algebra V.functionField Λ := N.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    let bX := pullback.fst b f
    let bY := pullback.fst b g
    let θX := coefficientBaseChangeIso k K f
    let θY := coefficientBaseChangeIso k K g
    ∀ (I : U ≅ V) (_hI : I.hom ≫ bY = bX) (t : fiber (x ≫ I.hom) ≅ fiber y),
      0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
        (Nat.card (GeometricBoundaryPoint k K c j) : ℤ) →
      (∀ (σ : Gal(K/k)) (v : TopologicalAbelianization (Aut (fiber x))),
        geometricAbelianMap x y I.hom t (geometricAbelianGaloisAction k K X f x σ v) =
          geometricAbelianGaloisAction k K Y g y σ (geometricAbelianMap x y I.hom t v)) →
      ∀ σ : Gal(K/k), (θX σ).hom ≫ I.hom = I.hom ≫ (θY σ).hom := by
  intro f b U V hU hV M N Ω Λ algU algV x y bX bY θX θY I hI t hHyper hA σ
  let : IsSepClosure U.functionField Ω := M.geometricClosure
  let : CompactSpace U := inferInstanceAs (CompactSpace (pullback b f : Scheme))
  have hX (u : Gal(K/k)) (s : fiber (x ≫ (θX u).hom) ≅ fiber x)
      (v : TopologicalAbelianization (Aut (fiber x))) :
      geometricAbelianMap x x (θX u).hom s v = geometricAbelianGaloisAction k K X f x u⁻¹ v :=
    geometricAbelianMap_of_tameGenericMarking k K f M u s v
  have hY (u : Gal(K/k)) (s : fiber (y ≫ (θY u).hom) ≅ fiber y)
      (v : TopologicalAbelianization (Aut (fiber y))) :
      geometricAbelianMap y y (θY u).hom s v = geometricAbelianGaloisAction k K Y g y u⁻¹ v :=
    geometricAbelianMap_of_tameGenericMarking k K g N u s v
  let C := Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op
  let A := θX σ ≪≫ I
  let B := I ≪≫ θY σ
  let base := bY ≫ C.inv
  have hAproj : A.hom ≫ bY = bX ≫ C.hom := by
    change ((θX σ).hom ≫ I.hom) ≫ bY = bX ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [Category.assoc, hI, coefficientBaseChangeIso_hom_fst]
  have hBproj : B.hom ≫ bY = bX ≫ C.hom := by
    change (I.hom ≫ (θY σ).hom) ≫ bY = bX ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
    rw [Category.assoc, coefficientBaseChangeIso_hom_fst, ← Category.assoc, hI]
  have hAbase : A.hom ≫ base = bX := by
    dsimp only [base]
    rw [← Category.assoc, hAproj, Category.assoc, C.hom_inv_id]
    exact Category.comp_id bX
  have hBbase : B.hom ≫ base = bX := by
    dsimp only [base]
    rw [← Category.assoc, hBproj, Category.assoc, C.hom_inv_id]
    exact Category.comp_id bX
  obtain ⟨tX⟩ := nonempty_fiber_iso (x ≫ (θX σ).hom) x
  obtain ⟨tY⟩ := nonempty_fiber_iso (y ≫ (θY σ).hom) y
  obtain ⟨tA⟩ := nonempty_fiber_iso (x ≫ A.hom) y
  obtain ⟨tB⟩ := nonempty_fiber_iso (x ≫ B.hom) y
  have hLeft : geometricAbelianMap x y A.hom tA =
      (geometricAbelianMap x y I.hom t).comp (geometricAbelianMap x x (θX σ).hom tX) :=
    fullAbelianMap_comp (θX σ).hom I.hom x x y tX t tA
  have hRight : geometricAbelianMap x y B.hom tB =
      (geometricAbelianMap y y (θY σ).hom tY).comp (geometricAbelianMap x y I.hom t) :=
    fullAbelianMap_comp I.hom (θY σ).hom x y y t tY tB
  have hEq : geometricAbelianMap x y A.hom tA = geometricAbelianMap x y B.hom tB := by
    rw [hLeft, hRight]
    apply DFunLike.ext
    intro v
    change geometricAbelianMap x y I.hom t (geometricAbelianMap x x (θX σ).hom tX v) =
      geometricAbelianMap y y (θY σ).hom tY (geometricAbelianMap x y I.hom t v)
    rw [hX, hY]
    exact hA σ⁻¹ v
  have hIso := coefficientSchemeIso_eq_of_geometricAbelianAction_eq_of_affineHyperbolic
    c j base y A B hAbase hBbase tA tB hHyper hEq
  exact congrArg Iso.hom hIso

end AnabelianGeometry.ArithmeticIsomorphisms
