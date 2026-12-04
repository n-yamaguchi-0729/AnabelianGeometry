module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GenusZeroPeripheralModel
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelBoundaryLabels
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalGenusZeroFiniteModelSupply
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.RepointedRationalModelInput
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelInclusion
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelPreimageData
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCorrespondence

/-! # The original aligned point and its finite boundary chart -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry.ProjSpace
open ProCGroups ProCGroups.ProC
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField.ArithmeticSection

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

local instance compactGenusZeroPeripheralKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (r : P →ₜ* Γ) :
    CompactSpace r.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker r).isClosedEmbedding_subtypeVal.compactSpace

/-- Use the original peripheral model and its actual finite marking in the
same chart, with all fields computed from one aligned finite model input. -/
theorem with_genusZeroPeripheralModel_of_finiteModel
    {k : Type} [Field k] [CharZero k]
    (X : GenusZeroHyperbolicCurve k)
    {Λ : Type} [Field Λ] [IsSepClosed Λ] (x : Spec (.of Λ) ⟶ X.toScheme)
    (E : IntermediateField k (AlgebraicClosure k)) [FiniteDimensional k E] [Infinite E]
    [IsSepClosure E (AlgebraicClosure k)] [T2Space Gal(AlgebraicClosure k/E)]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
    (A : GenusZeroFiniteRationalModel k E X.compactificationToBase X.openCurve)
    (ell : ℕ) [Fact ell.Prime]
    (h : alignedGenusZeroRationalModelInput k (AlgebraicClosure k) E X.compactificationToBase
      X.openCurve X.openNonempty A x ell)
    {R : Prop}
    (useModel :
      let Ω := AlgebraicClosure X.toScheme.functionField
      let κ := AlgebraicClosure k
      let M := projectiveLineRatFuncModel κ
      let f := X.toBase
      let T := geometricConstantCoverIso k E κ f
      let Jκ := rationalModelGeometricIso k E κ f A.labels A.openIso A.openBase
      let B := T.symm ≪≫ Jκ
      let U := X.geometricScheme
      let V := originalFieldGeometricScheme E κ A.labels
      let jV := rationalConfigurationBaseChangeChart E κ A.labels
      let j : U ⟶ M.C := B.hom ≫ jV
      let t := pullback.snd (specMap k κ) f
      ∀ (aV : Algebra V.functionField Ω),
      let _ : Algebra V.functionField Ω := aV
      let aU : Algebra U.functionField Ω := namedBaseTransportAmbientAlgebra B.symm Ω
      let _ : Module.IsTorsionFree V.functionField Ω := DivisionSemiring.to_moduleIsTorsionFree
      let _ : Module.IsTorsionFree U.functionField Ω := DivisionSemiring.to_moduleIsTorsionFree
      ∀ (_hV : IsAlgClosure V.functionField Ω) (_hU : IsAlgClosure U.functionField Ω)
        (a₀ : Algebra k Ω) (aκ : Algebra κ Ω),
      let _ : Algebra k Ω := a₀
      let _ : Algebra κ Ω := aκ
      let u := U.genericExtensionMorphism Ω
      let v := V.genericExtensionMorphism Ω
      let u₀ := u ≫ t
      ∀ (_hTower : IsScalarTower k κ Ω) (_hOpen : IsOpenImmersion j)
        (_hCompact : CompactSpace U)
        (eC : M.C ≅ pullback X.compactificationToBase (specMap k κ))
        (heC : eC.hom ≫ pullback.snd X.compactificationToBase (specMap k κ) = M.toBase)
        (hproj : j ≫ eC.hom ≫ pullback.fst X.compactificationToBase (specMap k κ) =
          t ≫ X.openCurve.ι) (hbase : j ≫ M.toBase = pullback.fst (specMap k κ) f)
        (hC : u ≫ pullback.fst (specMap k κ) f = ξ κ Ω)
        (hGeneric : u₀ = X.toScheme.genericExtensionMorphism Ω)
        (hb : u₀ ≫ f = ξ k Ω)
        (ha : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hb)).symm =
          ((nonempty_fiber_iso (u₀ ≫ f) (ξ k κ)).some).symm)
        (path : fiber x ≅ fiber u₀)
        (hpath : ∀ z, arithmeticFundamentalGroupHom k κ f u₀ (continuousConjAut path z) =
          arithmeticFundamentalGroupHom k κ f x z),
      let _P : GenusZeroPeripheralModel X x Ω :=
        { properIso := eC
          properBase := heC
          chart := j
          isOpen := _hOpen
          isCompact := _hCompact
          chartProjection := hproj
          chartBase := hbase
          functionAlgebra := aU
          functionClosure := _hU
          coefficientAlgebra := aκ
          baseAlgebra := a₀
          coefficientTower := _hTower
          geometricCoefficient := hC
          arithmeticGenericPoint := hGeneric
          arithmeticCoefficient := hb
          arithmeticAlignment := ha
          pointPath := path
          pointPath_marked := hpath }
      let q := arithmeticFundamentalGroupHom k κ f u₀
      let r := arithmeticProPMetabelianProjection ell q
      let qV := rationalConfigurationArithmeticProjection E κ A.labels Ω
      let F := (rationalConfigurationRetainedProjection E κ A.labels Ω ell).toMonoidHom
      let H := (nativeConstantCoverFixingGroup k κ E).toSubgroup
      let i := (nativeConstantCoverRestriction k κ E).toMonoidHom
      ∀ (hG : u ≫ B.hom = v) (S : MarkedModelPreimage r F H i)
        (c₀ : ArithmeticProPMetabelianQuotient ell q) (δ : Gal(κ/E))
        (_hLab : r c₀ = i δ)
        (_hMk : ∀ z : π₁ᵉᵗ(u),
          (S.equiv (arithmeticProPMetabelianMk ell qV
            (rationalConfigurationGeometricInclusion E κ A.labels Ω
              (namedModelPointedGroupEquiv B u v hG z)))).val =
            c₀ * arithmeticProPMetabelianMk ell q (fundamentalGroupHom t u z) * c₀⁻¹)
        (_hThree : 3 ≤ Nat.card (M.openBoundaryPlaces j)), R) : R := by
  let Ω := AlgebraicClosure X.toScheme.functionField
  let κ := AlgebraicClosure k
  let M := projectiveLineRatFuncModel κ
  unfold alignedGenusZeroRationalModelInput at h
  obtain ⟨tOld, htOld, hmOld, b, haOld, a, _, hU, hV, hyu, hyv, hG,
    hC, _, hxOld, hyOld, hJOld, _, eC, heC, hproj, hbase⟩ := h
  let f := X.toBase
  let T := geometricConstantCoverIso k E κ f
  let Jκ := rationalModelGeometricIso k E κ f A.labels A.openIso A.openBase
  let B := T.symm ≪≫ Jκ
  let Y := pullback (specMap E κ) (pullback.fst (specMap k E) f)
  let u := X.geometricScheme
  let V := originalFieldGeometricScheme E κ A.labels
  let : IsIntegral Y := IsIntegral.of_isIso T.inv
  let : Algebra Y.functionField Ω := a.toAlgebra
  let aV := namedBaseTransportAmbientAlgebra Jκ Ω
  let : Algebra V.functionField Ω := aV
  let : IsAlgClosure V.functionField Ω := hV
  let : Algebra u.functionField Ω := namedBaseTransportAmbientAlgebra B.symm Ω
  let : IsAlgClosure u.functionField Ω := hU
  let xi := X.toScheme.genericExtensionMorphism Ω
  let a₀ : Algebra k Ω := (Spec.preimage (xi ≫ f)).hom.toAlgebra
  let aκ : Algebra κ Ω := b.toRingHom.toAlgebra
  let tower : IsScalarTower k κ Ω :=
    IsScalarTower.of_algebraMap_eq fun z => (b.commutes z).symm
  let u₀ := u.genericExtensionMorphism Ω ≫ pullback.snd (specMap k κ) f
  have hActual : xi ≫ f = ξ k Ω := (Spec.map_preimage (xi ≫ f)).symm
  obtain ⟨t, ht, hb, ha, _⟩ := repoint_alignedArithmeticInput k κ Ω
    f x xi u₀ hxOld tOld htOld hActual haOld ell hmOld
  have hx : arithmeticConstantFieldLift k E κ f u₀ ≫ A.openIso.hom =
      rationalConfigurationArithmeticBasePoint E κ A.labels Ω :=
    (congrArg (fun z => arithmeticConstantFieldLift k E κ f z ≫ A.openIso.hom)
      hxOld).trans hJOld
  have hy : Y.genericExtensionMorphism Ω ≫
      pullback.snd (specMap E κ) (pullback.fst (specMap k E) f) =
        arithmeticConstantFieldLift k E κ f u₀ :=
    hyOld.trans (congrArg (arithmeticConstantFieldLift k E κ f) hxOld).symm
  let jV := rationalConfigurationBaseChangeChart E κ A.labels
  let j : u ⟶ M.C := B.hom ≫ jV
  let openJ : IsOpenImmersion j := by
    change IsOpenImmersion (B.hom ≫ jV)
    have : IsOpenImmersion jV :=
      rationalConfigurationBaseChangeChart_isOpenImmersion E κ A.labels
    infer_instance
  let compU : CompactSpace u := B.inv.homeomorph.compactSpace
  let q := arithmeticFundamentalGroupHom k κ f u₀
  let D := nativeConstantCoverProPMetabelianData k κ E ell f u₀
  let c₀ := arithmeticProPMetabelianMk ell q D.full.correction.val
  let δ := arithmeticConstantFieldComparisonOverE k E κ f u₀
  let S := nativePointedRationalModelPreimageData k κ E ell f u₀
    A.labels A.openIso A.openBase hx
  let : ConnectedSpace ↑(pullback (specMap E κ)
      (pullback.fst (originalConstantFieldCover k E).hom f)) :=
    inferInstanceAs (ConnectedSpace Y)
  have hmk := pointedRationalModelPreimage_geometricInclusion_mk k κ E ell
    f A.labels A.openIso A.openBase (u.genericExtensionMorphism Ω)
    (Y.genericExtensionMorphism Ω) hyu hyv hG hx S.comparison S.onRepresentatives hy
  have hlab := nativeConstantCoverProPMetabelian_correctionLabel k κ E ell f u₀
  have hthree : 3 ≤ Nat.card (M.openBoundaryPlaces j) := by
    rw [show M.openBoundaryPlaces j = M.openBoundaryPlaces jV from
      openBoundaryPlaces_comp_iso M B jV]
    exact rationalConfigurationBoundaryPlaces_card_ge_three E κ A.labels A.card_ge_three
  exact useModel aV hV hU a₀ aκ tower openJ compU eC heC hproj hbase hC hxOld hb ha t ht
    hG S.comparison c₀ δ hlab hmk hthree

end AnabelianGeometry.WeightFiltration
