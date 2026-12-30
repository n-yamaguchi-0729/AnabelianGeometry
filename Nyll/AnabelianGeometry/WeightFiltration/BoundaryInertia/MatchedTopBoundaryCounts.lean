module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaPointedChart
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.TameMixedInertiaTraceComparison

/-! # Intermediate boundary counts for matched actual top covers -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.ProC SchemeTheory

namespace AnabelianGeometry.WeightFiltration

/-- The matched pointed deck actions and proper kernels determine the
boundary counts of all intermediate covers of the original finite top
covers. The deck transformations are identified by their function-field
realizations on the two given charts. -/
theorem card_intermediateBoundary_eq_of_matched_topCovers
    {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K']
    {X Y : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    [Algebra K X.functionField] [Algebra K' Y.functionField]
    (WX : FiniteEtale X) (hWX : IsGalois WX) (WY : FiniteEtale Y) (hWY : IsGalois WY)
    (SX : Set (Place K X.functionField)) (SY : Set (Place K' Y.functionField))
    {D : Type*} [Group D] [Finite D] :
    let : IsGalois WX := hWX
    let : IsGalois WY := hWY
    let : IsIntegral WX.left := isIntegral_left_of_isConnected_finiteEtale WX
    let : IsIntegral WY.left := isIntegral_left_of_isConnected_finiteEtale WY
    let FX := X.functionField
    let FY := Y.functionField
    let LX := WX.left.functionField
    let LY := WY.left.functionField
    let : Algebra FX LX := finiteEtaleFunctionFieldAlgebra WX
    let : Algebra FY LY := finiteEtaleFunctionFieldAlgebra WY
    let : FiniteDimensional FX LX := finiteDimensional_functionField_of_finiteEtale_isConnected WX
    let : FiniteDimensional FY LY := finiteDimensional_functionField_of_finiteEtale_isConnected WY
    let : _root_.IsGalois FX LX := isGalois_functionField_of_isGalois_finiteEtale WX hWX
    let : _root_.IsGalois FY LY := isGalois_functionField_of_isGalois_finiteEtale WY hWY
    let : Algebra K LX := ((algebraMap FX LX).comp (algebraMap K FX)).toAlgebra
    let : Algebra K' LY := ((algebraMap FY LY).comp (algebraMap K' FY)).toAlgebra
    let : IsScalarTower K FX LX := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower K' FY LY := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (uX : D ≃* Gal(LX/FX)) (uY : D ≃* Gal(LY/FY))
      (hfiniteX : Finite (Place.galoisPlacePreimage (L := LX) SX))
      (hfiniteY : Finite (Place.galoisPlacePreimage (L := LY) SY))
      (hcyclicX : ∀ w : Place.galoisPlacePreimage (L := LX) SX,
        IsCyclic (MulAction.stabilizer Gal(LX/FX) w))
      (hcyclicY : ∀ w : Place.galoisPlacePreimage (L := LY) SY,
        IsCyclic (MulAction.stabilizer Gal(LY/FY) w))
      [IsCurveOver K LX] [Algebra.EssFiniteType K LX] [CompactSpace WX.left]
      [IsCurveOver K' LY] [Algebra.EssFiniteType K' LY] [CompactSpace WY.left]
      (MX : CurveModel K LX) (MY : CurveModel K' LY)
      (jX : WX.left ⟶ MX.C) [IsOpenImmersion jX] (hjX : DenseRange jX)
      (jY : WY.left ⟶ MY.C) [IsOpenImmersion jY] (hjY : DenseRange jY)
      [Nonempty (MX.openBoundaryPlaces jX)] [Nonempty (MY.openBoundaryPlaces jY)]
      (_hfieldX : ∀ z : LX, jX.denseFieldMap hjX (MX.ffEquiv z) = z)
      (_hfieldY : ∀ z : LY, jY.denseFieldMap hjY (MY.ffEquiv z) = z)
      (_hboundaryX : MX.openBoundaryPlaces jX = {v : Place K LX | v.restrict FX ∈ SX})
      (_hboundaryY : MY.openBoundaryPlaces jY = {v : Place K' LY | v.restrict FY ∈ SY})
      (Ω Λ : Type) [Field Ω] [Algebra LX Ω] [IsSepClosed Ω] [IsSepClosure LX Ω]
      [Field Λ] [Algebra LY Λ] [IsSepClosed Λ] [IsSepClosure LY Λ]
      (ℓ : ℕ) [Fact ℓ.Prime] (_hℓX : IsUnit (ℓ : K)) (_hℓY : IsUnit (ℓ : K')),
      let CX := Inertia.pointedGaloisCoverBoundaryPlaceChart WX hWX SX uX hfiniteX hcyclicX
      let CY := Inertia.pointedGaloisCoverBoundaryPlaceChart WY hWY SY uY hfiniteY hcyclicY
      let x := WX.left.genericExtensionMorphism Ω
      let y := WY.left.genericExtensionMorphism Λ
      let δX := uX.trans (finiteEtaleAutOpFunctionFieldMulEquiv WX hWX).symm
      let δY := uY.trans (finiteEtaleAutOpFunctionFieldMulEquiv WY hWY).symm
      let dX := fun g : D => (δX g).unop.asIso.inv.left
      let dY := fun g : D => (δY g).unop.asIso.inv.left
      ∀ (e : AbelianProPQuotient ℓ (π₁ᵉᵗ(x)) ≃ₜ* AbelianProPQuotient ℓ (π₁ᵉᵗ(y)))
        (_hkernel : ((AbelianProPQuotient.map ℓ (fundamentalGroupHom jX x)).toMonoidHom.ker).map
          e.toMonoidHom = (AbelianProPQuotient.map ℓ (fundamentalGroupHom jY y)).toMonoidHom.ker)
        (_hdeck : ∀ g : D, ∃ (tx : FiniteEtale.pullback (dX g) ⋙ fiber x ≅ fiber x)
          (ty : FiniteEtale.pullback (dY g) ⋙ fiber y ≅ fiber y),
          ∀ a, e (AbelianProPQuotient.map ℓ (autHomOfCompIso (FiniteEtale.pullback (dX g)) tx) a) =
            AbelianProPQuotient.map ℓ (autHomOfCompIso (FiniteEtale.pullback (dY g)) ty) (e a))
        (H : Subgroup D), Nat.card (CX.IntermediateBoundary H) =
          Nat.card (CY.IntermediateBoundary H) := by
  intro gWX gWY intX intY FX FY LX LY algFX algFY dimX dimY galX galY algK algK' twX twY
    uX uY hfiniteX hfiniteY hcyclicX hcyclicY curveX ftX compactX curveY ftY compactY
    MX MY jX ojX hjX jY ojY hjY neX neY hfieldX hfieldY hboundaryX hboundaryY
    Ω Λ fΩ aΩ sepΩ clΩ fΛ aΛ sepΛ clΛ ℓ pℓ hℓX hℓY CX CY x y δX δY dX dY
    e hkernel hdeck H
  let : Finite (Place.galoisPlacePreimage (L := LX) SX) := hfiniteX
  let : Finite (Place.galoisPlacePreimage (L := LY) SY) := hfiniteY
  let : Finite (MX.openBoundaryPlaces jX) :=
    Finite.of_equiv (Place.galoisPlacePreimage (L := LX) SX) (Set.equivOfEq hboundaryX).symm
  let : Finite (MY.openBoundaryPlaces jY) :=
    Finite.of_equiv (Place.galoisPlacePreimage (L := LY) SY) (Set.equivOfEq hboundaryY).symm
  apply CX.card_intermediateBoundary_eq_of_card_fixedBy_eq CY _ H
  intro actX actY g
  obtain ⟨tx, ty, htxyt⟩ := hdeck g
  obtain ⟨TX, hTX, htraceX⟩ :=
    exists_actualDeck_boundaryTrace WX hWX SX MX jX hjX hfieldX hboundaryX Ω ℓ hℓX (δX g)
  obtain ⟨TY, hTY, htraceY⟩ :=
    exists_actualDeck_boundaryTrace WY hWY SY MY jY hjY hfieldY hboundaryY Λ ℓ hℓY (δY g)
  have htrace := actualBoundaryTrace_eq_of_primaryDeckComparison MX MY jX hjX jY hjY
    x y ℓ hℓX hℓY (dX g) (dY g) tx ty e hkernel htxyt TX TY hTX hTY
  change Nat.card (MulAction.fixedBy (Place.galoisPlacePreimage (L := LX) SX) (uX g)) =
    Nat.card (MulAction.fixedBy (Place.galoisPlacePreimage (L := LY) SY) (uY g))
  rw [← (finiteEtaleAutOpFunctionFieldMulEquiv WX hWX).apply_symm_apply (uX g),
    ← (finiteEtaleAutOpFunctionFieldMulEquiv WY hWY).apply_symm_apply (uY g)]
  exact card_fixed_eq_of_boundaryTrace_eq ℓ htraceX htraceY htrace

end AnabelianGeometry.WeightFiltration
