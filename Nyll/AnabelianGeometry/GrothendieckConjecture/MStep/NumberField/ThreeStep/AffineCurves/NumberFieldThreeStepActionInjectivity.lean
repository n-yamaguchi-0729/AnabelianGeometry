/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.CharacteristicZeroCurveIsomMaps
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepSchemeGeometricAction
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.OriginalCurveIsomorphismUniqueness
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameOriginalBoundaryChart
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianActionDescent
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusOriginalBase
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.AllGenusAbelianIsoUniqueness
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.ModelOverlap
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint

/-! # Uniqueness from the full abelian action of the literal geometric curve -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups.Abelian TopologicalSpace
open EtaleFundamentalGroups.Tame
open AnabelianGeometry.FiniteField AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.WeightFiltration
open AlgebraicGeometry.Scheme.TwoAffineOpenCover (specMap)

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- A coefficient-linear isomorphism of the original open curves is determined
by its action on the entire literal geometric abelianization. -/
theorem originalSchemeIso_eq_of_geometricAbelianAction_eq_of_affineHyperbolic
    {k K Ω Λ : Type} [Field k] [Field K] [Algebra k K] [CharZero K] [IsAlgClosed K]
    [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    {C X Y : Scheme} [IsIntegral C] [IsAffine X] (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : X ⟶ C) [IsOpenImmersion j] (g : Y ⟶ Spec (.of k)) :
    let f := j ≫ c
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    ∀ [IsIntegral U] [CompactSpace U] [ConnectedSpace V]
      [Algebra U.functionField Ω] [IsSepClosure U.functionField Ω],
    let x := U.genericExtensionMorphism Ω
    ∀ (y : Spec (.of Λ) ⟶ V) (I J : X ≅ Y)
      (hI : I.hom ≫ g = f) (hJ : J.hom ≫ g = f)
      (A : TopologicalAbelianization (Aut (fiber x)) → TopologicalAbelianization (Aut (fiber y))),
    let Ibar := coefficientBaseChangeSchemeIso b f g I hI
    let Jbar := coefficientBaseChangeSchemeIso b f g J hJ
    ∀ (tI : fiber (x ≫ Ibar.hom) ≅ fiber y) (tJ : fiber (x ≫ Jbar.hom) ≅ fiber y),
      0 < 2 * (geometricGenus k c : ℤ) - 2 + (Nat.card (GeometricBoundaryPoint k K c j) : ℤ) →
      (∀ z, geometricAbelianMap x y Ibar.hom tI z = A z) →
      (∀ z, geometricAbelianMap x y Jbar.hom tJ z = A z) → I = J := by
  intro f b U V hU hCompact hV hA hSep x y I J hI hJ A Ibar Jbar tI tJ hHyper hAI hAJ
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
      (jbar.functionFieldMap hj).comp M.ffEquiv.toRingHom := rfl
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
  have hGen : geometricGenus K M.toBase = geometricGenus k c := by
    exact (geometricGenus_eq_nativeFunctionField K cbar).trans
      (geometricGenus_eq_genusFF_coefficientPullback k K c).symm
  have hNum : 0 < 2 * (geometricGenus K M.toBase : ℤ) +
      (Nat.card (M.openBoundaryPlaces jbar) : ℤ) - 2 := by
    rw [hGen, ← hCard]
    omega
  let : Algebra K U.functionField :=
    (e.toRingHom.comp (algebraMap K Cbar.functionField)).toAlgebra
  let : CharZero U.functionField :=
    Algebra.charZero_of_charZero (R := K) (A := U.functionField)
  let : IsAlgClosure U.functionField Ω := inferInstance
  have hIbar : Ibar.hom ≫ pullback.fst b g = jbar ≫ M.toBase :=
    (coefficientBaseChangeSchemeIso_fst b f g I hI).trans hb.symm
  have hJbar : Jbar.hom ≫ pullback.fst b g = jbar ≫ M.toBase :=
    (coefficientBaseChangeSchemeIso_fst b f g J hJ).trans hb.symm
  have hmaps : geometricAbelianMap x y Ibar.hom tI = geometricAbelianMap x y Jbar.hom tJ :=
    DFunLike.ext _ _ fun z => (hAI z).trans (hAJ z).symm
  let z := x ≫ Ibar.hom
  obtain ⟨tz⟩ := nonempty_fiber_iso y z
  have hEq : geometricAbelianMap x z Ibar.hom (tI ≪≫ tz) =
      geometricAbelianMap x z Jbar.hom (tJ ≪≫ tz) := by
    rw [geometricAbelianMap_changeTarget, geometricAbelianMap_changeTarget, hmaps]
  have he := openCurveIso_eq_of_fullAbelianAction_eq_of_affineHyperbolic M jbar hj heField Q
    hNum (pullback.fst b g) z Ibar Jbar hIbar hJbar (tI ≪≫ tz) (tJ ≪≫ tz) hEq
  let r := pullback.snd b f
  let _ : Epi r := Flat.epi_of_flat_of_surjective r
  have hprojI := coefficientBaseChangeSchemeIso_snd b f g I hI
  have hprojJ := coefficientBaseChangeSchemeIso_snd b f g J hJ
  apply Iso.ext
  apply (cancel_epi r).mp
  exact hprojI.symm.trans ((congrArg (fun E : U ≅ V =>
    E.hom ≫ pullback.snd b g) he).trans hprojJ)

/-- The entire geometric abelian action of an actual three-step outer
class distinguishes all linear isomorphisms from an affine hyperbolic curve. -/
theorem geometricAbelianActionOfThreeStepOuter_schemeIso_injective
    (k : Type) [Field k] [CharZero k] [Field.FG k]
    {C D X Y : Scheme} [IsAffine X] [IsIntegral C] [IsIntegral D] [IsIntegral X] [IsIntegral Y]
    [CompactSpace X] [CompactSpace Y] [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k)) [IsProper c] [IsProper d]
    [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral c] [GeometricallyIntegral d]
    (j : X ⟶ C) (i : Y ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]
    [GeometricallyConnected (i ≫ d)] :
    let K := AlgebraicClosure k
    let b := Spec.algebraMap k K
    let f := j ≫ c
    let g := i ≫ d
    let U := pullback b f
    let V := pullback b g
    let _ : IsIntegral U := EtaleFundamentalGroups.Tame.originalGeometricOpen_isIntegral k K c j
    let _ : IsIntegral V := EtaleFundamentalGroups.Tame.originalGeometricOpen_isIntegral k K d i
    let _ : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace (pullback.snd b f)
    let m := tameGenericMarking k K f
    let n := tameGenericMarking k K g
    let Ω := SeparableClosure X.functionField
    let Λ := SeparableClosure Y.functionField
    let _ : Algebra U.functionField Ω := m.fieldAlgebra
    let _ : Algebra V.functionField Λ := n.fieldAlgebra
    let x := U.genericExtensionMorphism Ω
    let y := V.genericExtensionMorphism Λ
    (0 < 2 * (geometricGenus k c : ℤ) - 2 + (Nat.card (GeometricBoundaryPoint k K c j) : ℤ)) →
    ∀ sigma : Set ℕ,
      Function.Injective (fun I : Over.mk f ≅ Over.mk g =>
        geometricAbelianActionOfThreeStepOuter k K f g x y sigma
          (threeStepOuterOfSchemeIso k f g (x ≫ pullback.snd b f) (y ≫ pullback.snd b g)
            ((Over.forget _).mapIso I) I.hom.w)) := by
  intro K b f g U V hU hV hUcomp m n Ω Λ algX algY x y hHyper sigma
  let : IsSepClosure U.functionField Ω := m.geometricClosure
  intro I J h
  let F := Over.forget (Spec (.of k))
  let I₀ := F.mapIso I
  let J₀ := F.mapIso J
  have hI : I₀.hom ≫ g = f := I.hom.w
  have hJ : J₀.hom ≫ g = f := J.hom.w
  have hfg : Field.FG k := inferInstance
  obtain ⟨tI, hAI⟩ :=
    exists_threeStepOuter_geometricAbelianAction_of_schemeIso k hfg f g m n I₀ hI sigma
  obtain ⟨tJ, hAJ⟩ :=
    exists_threeStepOuter_geometricAbelianAction_of_schemeIso k hfg f g m n J₀ hJ sigma
  have hAb := congrArg
    (fun e => ContinuousMonoidHom.toContinuousMonoidHom e) h
  have hEq := hAI.symm.trans (hAb.trans hAJ)
  let A := geometricAbelianMap x y (coefficientBaseChangeSchemeIso b f g I₀ hI).hom tI
  have hIso := originalSchemeIso_eq_of_geometricAbelianAction_eq_of_affineHyperbolic c j g
    y I₀ J₀ hI hJ A tI tJ hHyper (fun _ => rfl) (fun z => DFunLike.congr_fun hEq.symm z)
  apply Iso.ext
  apply F.map_injective
  exact congrArg Iso.hom hIso

end AnabelianGeometry.ArithmeticIsomorphisms
