/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.GeometricKernel.AffineGeometricCurveNumerics
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.OpenCurveSlim
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenus
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # The center of the full geometric kernel of an affine hyperbolic curve -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups
open AnabelianGeometry.FiniteField AnabelianGeometry.GeometricFundamentalGroup
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The full arithmetic kernel of an affine hyperbolic curve in
characteristic zero is center-free at the literal geometric projection. -/
theorem affineHyperbolic_geometricKernel_center_eq_bot
    (k K : Type) [Field k] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
    {C X : Scheme} [IsIntegral C] [IsIntegral X] [IsAffine X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]
    (h : 0 < 2 * (SmoothProperCurve.geometricGenus k c : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k K c j) : ℤ)) :
    let b := Spec.algebraMap k K
    let f := j ≫ c
    let U := (pullback b f : Scheme)
    ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U),
    Subgroup.center (arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)).ker = ⊥ := by
  intro b f U Ω hΩ hsΩ x
  let Cbar := (pullback b c : Scheme)
  let cbar := pullback.fst b c
  let jbar := coefficientModelMap b c j
  let : GeometricallyIntegral f := GeometricallyIntegral.comp_of_isOpenImmersion j c
  let : IsIntegral U := GeometricallyIntegral.geometrically_isIntegral (f := f)
    b (pullback.snd b f) (pullback.fst b f) (IsPullback.of_hasPullback b f).flip
  let : IsIntegral Cbar := GeometricallyIntegral.geometrically_isIntegral (f := c)
    b (pullback.snd b c) cbar (IsPullback.of_hasPullback b c).flip
  let : Algebra K Cbar.functionField := (baseToFunctionField cbar).toAlgebra
  let M := CurveModel.ofSmoothProperCurve cbar
  let hOpen : IsOpenImmersion jbar := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback b c j).flip inferInstance
  let jM : U ⟶ M.C := jbar
  let : IsOpenImmersion jM := hOpen
  let : IsAffine U := inferInstance
  let : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
  let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 j c
  let : Smooth (pullback.fst b f) := MorphismProperty.of_isPullback (P := @Smooth)
    (IsPullback.of_hasPullback b f).flip (SmoothOfRelativeDimension.smooth 1 f)
  let : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (pullback.fst b f)
  let : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst b f)
  let : IsLocallyNoetherian Cbar := LocallyOfFiniteType.isLocallyNoetherian cbar
  let : QuasiSeparatedSpace M.C := inferInstanceAs (QuasiSeparatedSpace Cbar)
  let : QuasiCompact jM := quasiCompact_of_compactSpace jM
  let : QuasiSeparated jM := QuasiSeparated.of_quasiSeparatedSpace jM
  let B := M.openBoundaryPlaces jM
  have hB : B.Nonempty := by
    obtain ⟨w⟩ := (Nat.card_pos_iff.mp (openBoundary_card_pos_of_isAffine M jM)).1
    exact ⟨w.val, w.property⟩
  have hCard : Nat.card (GeometricBoundaryPoint k K c j) = Nat.card B :=
    Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k K c j)
  have hGen := geometricGenus_eq_genusFF_coefficientPullback k K c
  let hFinite := M.openBoundaryPlaces_finite jM
  let : Fintype B := hFinite.fintype
  have hCard' : hFinite.toFinset.card = Nat.card B := by
    rw [Set.Finite.card_toFinset, Nat.card_eq_fintype_card]
  have hHyp : 0 < 2 * (genusFF K Cbar.functionField : ℤ) + hFinite.toFinset.card - 2 := by
    rw [← hGen, hCard', ← hCard]
    omega
  have hc := center_eq_bot_of_isSlim (isSlim_fundamentalGroup_open_hyperbolic M jM hB hHyp x)
  let e := geometricFundamentalGroupKernelEquiv k K X f x
  rw [← Subgroup.map_center_eq e.toMulEquiv, hc, Subgroup.map_bot]

end AnabelianGeometry.ArithmeticIsomorphisms
