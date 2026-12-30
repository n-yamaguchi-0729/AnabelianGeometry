module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GenusZeroPeripheralModel
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.CurveArithmeticMetabelianKernel
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.BoundaryModelTransport

/-! # Center-freeness and boundary transport in the original charts -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.ProjSpace
open AnabelianGeometry.GeometricFundamentalGroup
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra Polynomial.algebra
  markedCuspSourceSMulRatFunc markedCuspSourceCurve

/-- The retained geometric kernel at the aligned point has trivial center
on the given original hyperbolic chart. -/
theorem GenusZeroPeripheralModel.center_eq_bot
    {k : Type} [Field k] [CharZero k] {X : GenusZeroHyperbolicCurve k}
    {Λ Ω : Type} [Field Λ] [Field Ω] [IsSepClosed Λ] [IsSepClosed Ω] [IsAlgClosed Ω]
    [Algebra X.toScheme.functionField Ω]
    {x : Spec (.of Λ) ⟶ X.toScheme} (P : GenusZeroPeripheralModel X x Ω)
    (ell : ℕ) [Fact ell.Prime]
    (hthree : 3 ≤ Nat.card
      ((projectiveLineRatFuncModel (AlgebraicClosure k)).openBoundaryPlaces P.chart)) :
    Subgroup.center (X.metabelianMarking P.arithmeticPoint ell).toMonoidHom.ker = ⊥ := by
  let κ := AlgebraicClosure k
  let M := projectiveLineRatFuncModel κ
  let U := X.geometricScheme
  let j := P.chart
  let : CompactSpace U := P.isCompact
  let : IsOpenImmersion j := P.isOpen
  let properties := @rationalOriginalChart_geometry κ _ U _ P.isCompact j P.isOpen
  let : IsNormalIntegral U := properties.1
  let : IsLocallyNoetherian U := properties.2.1
  let : QuasiCompact j := properties.2.2.1
  let : QuasiSeparated j := properties.2.2.2
  let : Algebra U.functionField Ω := P.functionAlgebra
  let xi := U.genericExtensionMorphism Ω
  have hcard : 3 ≤ Nat.card (M.openBoundaryPlaces j) := hthree
  obtain ⟨v⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (M.openBoundaryPlaces j) from
    lt_of_lt_of_le (by decide : 0 < 3) hcard)).1
  have hr : 2 ≤ 2 * genusFF κ (RatFunc κ) + (Nat.card (M.openBoundaryPlaces j) - 1) := by
    omega
  exact center_eq_bot_arithmeticProPMetabelianKernel k κ X.toScheme X.toBase xi ell M j
    ⟨v.val, v.property⟩ hr

/-- Equal descriptions of the two charts give the same boundary isomorphism,
after transporting their source and target subtypes. -/
theorem boundaryPlaceEquivOfModelIso_changeCharts
    {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    (M : CurveModel K F) (N : CurveModel K L)
    {X Y : Scheme} (jX jX' : X ⟶ M.C) (jY jY' : Y ⟶ N.C)
    (hX : jX = jX') (hY : jY = jY')
    (e : M.C ≅ N.C) (i : X ≅ Y)
    (hi : i.hom ≫ jY = jX ≫ e.hom) (hi' : i.hom ≫ jY' = jX' ≫ e.hom) :
    let a := Set.equivOfEq (congrArg M.openBoundaryPlaces hX)
    let b := Set.equivOfEq (congrArg N.openBoundaryPlaces hY)
    boundaryPlaceEquivOfModelIso M N jX jY e i hi =
      a.trans ((boundaryPlaceEquivOfModelIso M N jX' jY' e i hi').trans b.symm) := by
  intro a b
  apply Equiv.ext
  intro v
  apply Subtype.ext
  apply N.placeEquiv.symm.injective
  apply Subtype.ext
  exact (boundaryPlaceEquivOfModelIso_center M N jX jY e i hi v).trans
    (boundaryPlaceEquivOfModelIso_center M N jX' jY' e i hi' (a v)).symm

end AnabelianGeometry.WeightFiltration
