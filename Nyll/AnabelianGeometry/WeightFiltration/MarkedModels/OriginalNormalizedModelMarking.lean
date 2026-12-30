module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.AlignedFiniteModelOriginalPoints
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GenusZeroPeripheralModel
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalGenusZeroFiniteModelSupply

/-! # The normalized finite model at the same original marked point -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.SmoothProperCurve

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem transport_coefficientAlignment
    (k κ Ω : Type) [Field k] [Field κ] [Field Ω] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ] [IsSepClosed Ω]
    [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (x y : Spec (.of Ω) ⟶ X) (h : y = x)
    (hx : x ≫ f = ξ k Ω)
    (ha : fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hx)).symm =
      ((nonempty_fiber_iso (x ≫ f) (ξ k κ)).some).symm) :
    ∃ hy : y ≫ f = ξ k Ω,
      fieldFiberExtensionIso k κ Ω ≪≫ (eqToIso (congrArg fiber hy)).symm =
        ((nonempty_fiber_iso (y ≫ f) (ξ k κ)).some).symm := by
  subst y
  exact ⟨hx, ha⟩

/-- The finite model obtained after normalization and coefficient extension
uses the same original geometric point and coefficient embedding. -/
theorem GenusZeroPeripheralModel.exists_normalized_points
    {k : Type} [Field k] [CharZero k] {X : GenusZeroHyperbolicCurve k}
    {Λ Ω : Type} [Field Λ] [IsSepClosed Λ] [Field Ω] [IsAlgClosed Ω] [IsSepClosed Ω]
    [Algebra X.toScheme.functionField Ω] [IsAlgClosure X.toScheme.functionField Ω]
    {x : Spec (.of Λ) ⟶ X.toScheme} (P : GenusZeroPeripheralModel X x Ω)
    (L : IntermediateField k (AlgebraicClosure k)) [FiniteDimensional k L] [Infinite L]
    [IsSepClosure L (AlgebraicClosure k)]
    [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k L)))]
    (A : GenusZeroFiniteRationalModel k L X.compactificationToBase X.openCurve) :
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
    let _iY : IsIntegral Y := IsIntegral.of_isIso T.inv
    let _AU : Algebra U.functionField Ω := P.functionAlgebra
    let u := U.genericExtensionMorphism Ω
    let u₀ := P.arithmeticPoint
    let _Aκ : Algebra κ Ω := P.coefficientAlgebra
    let _Ak : Algebra k Ω := P.baseAlgebra
    ∃ a : Y.functionField →+* Ω,
      let _AY : Algebra Y.functionField Ω := a.toAlgebra
      let _AV : Algebra V.functionField Ω := namedBaseTransportAmbientAlgebra Jκ Ω
      let y := Y.genericExtensionMorphism Ω
      let v := V.genericExtensionMorphism Ω
      IsAlgClosure V.functionField Ω ∧
      namedBaseTransportAmbientAlgebra B.symm Ω = _AU ∧
      v ≫ pullback.fst (specMap L κ) ((rationalConfigurationOpen A.labels).ι ≫ π L 1) = ξ κ Ω ∧
      y ≫ T.hom = u ∧ y ≫ Jκ.hom = v ∧ u ≫ B.hom = v ∧
      y ≫ pullback.snd (specMap L κ) c = arithmeticConstantFieldLift k L κ f u₀ ∧
      arithmeticConstantFieldLift k L κ f u₀ ≫ J.hom =
        rationalConfigurationArithmeticBasePoint L κ A.labels Ω := by
  intro κ f U V J hJ c Y T Jκ B iY AU u u₀ Aκ Ak
  let : IsScalarTower k κ Ω := P.coefficientTower
  let : IsIntegral (pullback (specMap k L) f) :=
    IsIntegral.of_isIso (pullbackSymmetry f (specMap k L)).hom
  let ξ₀ := X.toScheme.genericExtensionMorphism Ω
  obtain ⟨hbase, halign⟩ := transport_coefficientAlignment k κ Ω f u₀ ξ₀
    P.arithmeticGenericPoint.symm P.arithmeticCoefficient P.arithmeticAlignment
  obtain ⟨a, ha⟩ := exists_aligned_finiteModel_points_same_original k L κ Ω f hbase halign
    A.labels J hJ P.geometricCoefficient P.arithmeticGenericPoint
  refine ⟨a, ?_⟩
  intro AY AV y v
  obtain ⟨_, hV, hA, hyu, hyv, huv, hcoeff, hy, hx⟩ := ha
  exact ⟨hV, hA, hcoeff, hyu, hyv, huv, hy, hx⟩

end AnabelianGeometry.WeightFiltration
