module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalNormalizedModelMarking
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelInclusion
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.PointedRationalModelPreimageData
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SplitMarkedBoundaryCorrespondence

/-! # A normalized finite model with its actual original marking -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.FiniteField.ArithmeticSection
open ProCGroups ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

local instance compactNormalizedMarkedModelKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (r : P →ₜ* Γ) :
    CompactSpace r.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker r).isClosedEmbedding_subtypeVal.compactSpace

/-- Use the aligned normalized points and original finite preimage, with
the same correction and exact comparison on all geometric representatives. -/
theorem with_genusZeroNormalizedMarkedModel
    {k : Type} [Field k] [CharZero k] {X : GenusZeroHyperbolicCurve k}
    {Λ Ω : Type} [Field Λ] [IsSepClosed Λ] [Field Ω] [IsAlgClosed Ω] [IsSepClosed Ω]
    [Algebra X.toScheme.functionField Ω] [IsAlgClosure X.toScheme.functionField Ω]
    {x : Spec (.of Λ) ⟶ X.toScheme} (P : GenusZeroPeripheralModel X x Ω)
    (L : IntermediateField k (AlgebraicClosure k)) [FiniteDimensional k L] [Infinite L]
    [IsSepClosure L (AlgebraicClosure k)] [T2Space Gal(AlgebraicClosure k/L)]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k L)))]
    (A : GenusZeroFiniteRationalModel k L X.compactificationToBase X.openCurve)
    (ell : ℕ) [Fact ell.Prime] {R : Prop}
    (useModel :
      let κ := AlgebraicClosure k
      let f := X.toBase
      let U := X.geometricScheme
      let V := originalFieldGeometricScheme L κ A.labels
      let J := A.openIso
      let hJ := A.openBase
      let c := pullback.fst (specMap k L) f
      let Y := pullback (specMap L κ) c
      let T := geometricConstantCoverIso k L κ f
      let Jκ := rationalModelGeometricIso k L κ f A.labels J hJ
      let B := T.symm ≪≫ Jκ
      let _ : IsIntegral Y := IsIntegral.of_isIso T.inv
      let AU : Algebra U.functionField Ω := P.functionAlgebra
      let _ : Algebra κ Ω := P.coefficientAlgebra
      let _ : Algebra k Ω := P.baseAlgebra
      let _ : IsScalarTower k κ Ω := P.coefficientTower
      let u := U.genericExtensionMorphism Ω
      let u₀ := P.arithmeticPoint
      let t := pullback.snd (specMap k κ) f
      ∀ (a : Y.functionField →+* Ω),
      let _ : Algebra Y.functionField Ω := a.toAlgebra
      let _ : Algebra V.functionField Ω := namedBaseTransportAmbientAlgebra Jκ Ω
      let _ : Module.IsTorsionFree V.functionField Ω := DivisionSemiring.to_moduleIsTorsionFree
      let v := V.genericExtensionMorphism Ω
      ∀ (_hV : IsAlgClosure V.functionField Ω)
        (_hAmbient : namedBaseTransportAmbientAlgebra B.symm Ω = AU)
        (_hCoeff : v ≫ pullback.fst (specMap L κ) ((rationalConfigurationOpen A.labels).ι ≫ π L 1) =
          ξ κ Ω)
        (huv : u ≫ B.hom = v),
      let q := arithmeticFundamentalGroupHom k κ f u₀
      let r := arithmeticProPMetabelianProjection ell q
      let qV := rationalConfigurationArithmeticProjection L κ A.labels Ω
      let F := (rationalConfigurationRetainedProjection L κ A.labels Ω ell).toMonoidHom
      let H := (nativeConstantCoverFixingGroup k κ L).toSubgroup
      let i := (nativeConstantCoverRestriction k κ L).toMonoidHom
      let D := nativeConstantCoverProPMetabelianData k κ L ell f u₀
      let correction := arithmeticProPMetabelianMk ell q D.full.correction.val
      let δ := arithmeticConstantFieldComparisonOverE k L κ f u₀
      ∀ (S : MarkedModelPreimage r F H i)
        (_hmk : ∀ z : π₁ᵉᵗ(u),
          (S.equiv (arithmeticProPMetabelianMk ell qV
            (rationalConfigurationGeometricInclusion L κ A.labels Ω
              (namedModelPointedGroupEquiv B u v huv z)))).val =
            correction * arithmeticProPMetabelianMk ell q (fundamentalGroupHom t u z) *
              correction⁻¹)
        (_hδ : r correction = i δ), R) : R := by
  obtain ⟨a, hV, hAmbient, hCoeff, hyu, hyv, huv, hy, hx⟩ := P.exists_normalized_points L A
  let κ := AlgebraicClosure k
  let f := X.toBase
  let U := X.geometricScheme
  let V := originalFieldGeometricScheme L κ A.labels
  let Y := pullback (specMap L κ) (pullback.fst (specMap k L) f)
  let T := geometricConstantCoverIso k L κ f
  let Jκ := rationalModelGeometricIso k L κ f A.labels A.openIso A.openBase
  let : IsIntegral Y := IsIntegral.of_isIso T.inv
  let : ConnectedSpace ↑(pullback (specMap L κ)
      (pullback.fst (originalConstantFieldCover k L).hom f)) :=
    inferInstanceAs (ConnectedSpace Y)
  let : Algebra Y.functionField Ω := a.toAlgebra
  let : Algebra V.functionField Ω := namedBaseTransportAmbientAlgebra Jκ Ω
  let : IsAlgClosure V.functionField Ω := hV
  let : Algebra U.functionField Ω := P.functionAlgebra
  let u := U.genericExtensionMorphism Ω
  let y := Y.genericExtensionMorphism Ω
  let S := nativePointedRationalModelPreimageData k κ L ell f P.arithmeticPoint
    A.labels A.openIso A.openBase hx
  have hmk := pointedRationalModelPreimage_geometricInclusion_mk k κ L ell
    f A.labels A.openIso A.openBase u y hyu hyv huv hx S.comparison S.onRepresentatives hy
  have hδ := nativeConstantCoverProPMetabelian_correctionLabel k κ L ell f P.arithmeticPoint
  exact useModel a hV hAmbient hCoeff huv S.comparison hmk hδ

end AnabelianGeometry.WeightFiltration
