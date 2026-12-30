/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.FiniteField.GeometricBoundaryPlaceCardinality
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.OpenCoverH1Numerics
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.OpenCurveSlim
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.OpenCurveTorsionFree
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCurveSlim
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCurveTorsionFree
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenus
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-!
# Geometric kernels of smooth curves in characteristic zero

An open immersion with empty geometric boundary identifies the curve with its proper
model. This allows the proper and punctured cases to use the same geometric base point
and the same projection to the absolute Galois group.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve AlgebraicGeometry.SmoothProperCurve EtaleFundamentalGroups NeronModelInfra
open AnabelianGeometry.FiniteField
open ProCGroups.FiniteStepSolvableQuotients ProCGroups.Abelian

namespace AnabelianGeometry.ArithmeticIsomorphisms

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

/-- With no missing places, restriction preserves the entire finite étale category. -/
private theorem pullback_isEquivalence_of_empty_boundary
    {K F : Type} [Field K] [Field F] [Algebra K F] (M : CurveModel K F)
    {U : Scheme} [Nonempty U] (j : U ⟶ M.C) [IsOpenImmersion j]
    (hz : Nat.card (M.openBoundaryPlaces j) = 0) :
    (FiniteEtale.pullback j).IsEquivalence := by
  have : IsIso j := isIso_of_openBoundary_card_eq_zero M j hz
  unfold AlgebraicGeometry.FiniteEtale.pullback
  infer_instance

/-- The geometric kernel of a hyperbolic curve in characteristic zero has trivial
center, including when the curve is proper. -/
theorem hyperbolic_geometricKernel_center_eq_bot
    (k K : Type) [Field k] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
    {C X : Scheme} [IsIntegral C] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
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
  let : GeometricallyIntegral f := GeometricallyIntegral.comp_of_isOpenImmersion j c
  let : IsIntegral U := GeometricallyIntegral.geometrically_isIntegral (f := f)
    b (pullback.snd b f) (pullback.fst b f) (IsPullback.of_hasPullback b f).flip
  let : IsIntegral Cbar := GeometricallyIntegral.geometrically_isIntegral (f := c)
    b (pullback.snd b c) cbar (IsPullback.of_hasPullback b c).flip
  let : Algebra K Cbar.functionField := (baseToFunctionField cbar).toAlgebra
  let M := CurveModel.ofSmoothProperCurve cbar
  let jM : U ⟶ M.C := coefficientModelMap b c j
  let : IsOpenImmersion jM := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback b c j).flip inferInstance
  let : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace (pullback.snd b f)
  let B := M.openBoundaryPlaces jM
  have hCard : Nat.card (GeometricBoundaryPoint k K c j) = Nat.card B :=
    Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k K c j)
  have hGen := geometricGenus_eq_genusFF_coefficientPullback k K c
  have hh : 0 < 2 * (genusFF K Cbar.functionField : ℤ) + (Nat.card B : ℤ) - 2 := by
    rw [← hGen, ← hCard]
    omega
  have hc : Subgroup.center (Aut (fiber x)) = ⊥ := by
    by_cases hb : Nonempty B
    · obtain ⟨v⟩ := hb
      let : SmoothOfRelativeDimension 1 f := smoothOfRelativeDimension_comp 0 1 j c
      let : Smooth (pullback.fst b f) := MorphismProperty.of_isPullback (P := @Smooth)
        (IsPullback.of_hasPullback b f).flip (SmoothOfRelativeDimension.smooth 1 f)
      let : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (pullback.fst b f)
      let : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (pullback.fst b f)
      let : IsLocallyNoetherian Cbar := LocallyOfFiniteType.isLocallyNoetherian cbar
      let : QuasiSeparatedSpace M.C := inferInstanceAs (QuasiSeparatedSpace Cbar)
      let : QuasiCompact jM := quasiCompact_of_compactSpace jM
      let : QuasiSeparated jM := QuasiSeparated.of_quasiSeparatedSpace jM
      let hFinite := M.openBoundaryPlaces_finite jM
      let : Fintype B := hFinite.fintype
      have hCard' : hFinite.toFinset.card = Nat.card B := by
        rw [Set.Finite.card_toFinset, Nat.card_eq_fintype_card]
      apply center_eq_bot_of_isSlim
      apply isSlim_fundamentalGroup_open_hyperbolic M jM
        (show (M.openBoundaryPlaces jM).Nonempty from ⟨v.val, v.property⟩) _ x
      rw [hCard']
      exact hh
    · have : IsEmpty B := ⟨fun v => hb ⟨v⟩⟩
      have hz : Nat.card B = 0 := Nat.card_of_isEmpty
      have hg : 2 ≤ genusFF K Cbar.functionField := by
        rw [hz] at hh
        omega
      have : IsCurveOver K Cbar.functionField :=
        isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cbar (RingEquiv.refl _)
          (fun _ => rfl)
      have : (FiniteEtale.pullback jM).IsEquivalence :=
        pullback_isEquivalence_of_empty_boundary M jM hz
      let e := fundamentalGroupEquivOfPullbackEquivalence jM x
      have hProper := center_eq_bot_of_isSlim
        (isSlim_fundamentalGroup_proper_hyperbolic M hg (x ≫ jM))
      rw [← Subgroup.map_center_eq e.symm.toMulEquiv, hProper, Subgroup.map_bot]
  let e := geometricFundamentalGroupKernelEquiv k K X f x
  rw [← Subgroup.map_center_eq e.toMulEquiv, hc, Subgroup.map_bot]

/-- For any nonempty open of a smooth proper geometrically integral curve in
characteristic zero, the geometric fundamental group's abelianization is torsion-free. -/
theorem isMulTorsionFree_geometricAbelianization_of_openImmersion
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {X C : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : X ⟶ C) [IsOpenImmersion j]
    [CharZero K] [IsIntegral (pullback (Spec.algebraMap k K) (j ≫ c) : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) (j ≫ c)) :
    IsMulTorsionFree (TopologicalAbelianization (Aut (fiber y))) := by
  let b := Spec.algebraMap k K
  let U := (pullback b (j ≫ c) : Scheme)
  let Cbar := (pullback b c : Scheme)
  let cbar := pullback.fst b c
  let : IsIntegral Cbar := GeometricallyIntegral.geometrically_isIntegral (f := c)
    b (pullback.snd b c) cbar (IsPullback.of_hasPullback b c).flip
  let : Algebra K Cbar.functionField := (baseToFunctionField cbar).toAlgebra
  let M := CurveModel.ofSmoothProperCurve cbar
  let jM : U ⟶ M.C := coefficientModelMap b c j
  let : IsOpenImmersion jM := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback b c j).flip inferInstance
  let : CompactSpace U :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd b (j ≫ c))
  by_cases hb : Nonempty (M.openBoundaryPlaces jM)
  · obtain ⟨v⟩ := hb
    exact isMulTorsionFree_abelianization_fundamentalGroup_open_curve
      M jM ⟨v.val, v.property⟩ y
  have : IsEmpty (M.openBoundaryPlaces jM) := ⟨fun v => hb ⟨v⟩⟩
  have : (FiniteEtale.pullback jM).IsEquivalence :=
    pullback_isEquivalence_of_empty_boundary M jM Nat.card_of_isEmpty
  have : IsCurveOver K Cbar.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cbar (RingEquiv.refl _)
      (fun _ => rfl)
  let e := fundamentalGroupEquivOfPullbackEquivalence jM y
  have : IsMulTorsionFree (TopologicalAbelianization (Aut (fiber (y ≫ jM)))) :=
    isMulTorsionFree_abelianization_fundamentalGroup_proper_curve M (y ≫ jM)
  exact (ProCGroups.Abelian.TopologicalAbelianization.congr e).symm.isMulTorsionFree

end AnabelianGeometry.ArithmeticIsomorphisms
