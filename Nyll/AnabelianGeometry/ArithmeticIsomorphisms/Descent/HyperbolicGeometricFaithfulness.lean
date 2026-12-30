/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.HyperbolicAbelianFaithfulness

/-! # Geometric abelian faithfulness on the coefficient pullback -/

public section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open TopologicalSpace AnabelianGeometry.FiniteField AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- The full geometric abelian action determines an isomorphism over the
coefficient field for all hyperbolic types, including empty boundary. -/
theorem coefficientSchemeIso_eq_of_geometricAbelianAction_eq_of_hyperbolic
    {k K Ω Λ : Type} [Field k] [Field K] [Algebra k K] [CharZero K] [IsAlgClosed K]
    [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    {C X Y : Scheme} [IsIntegral C] [CompactSpace X] [QuasiSeparatedSpace X]
    (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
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
  intro f b U _hU _hCompact _hV _hSpaceU _hA _hSep x y I J hI hJ tI tJ hHyper hmaps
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
  let : IsCurveOver K Cbar.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one cbar
      (RingEquiv.refl _) (fun _ => rfl)
  let : IsOpenImmersion (show U ⟶ M.C from jbar) := hOpen
  have hb : jbar ≫ M.toBase = pullback.fst b f := pullback.lift_fst _ _ _
  have hCard : Nat.card (GeometricBoundaryPoint k K c j) =
      Nat.card (M.openBoundaryPlaces jbar) :=
    Nat.card_congr (geometricBoundaryPointEquiv_baseChangeBoundaryPlaces k K c j)
  have hGen : SmoothProperCurve.geometricGenus k c = genusFF K Cbar.functionField :=
    geometricGenus_eq_genusFF_coefficientPullback k K c
  have hNum : 0 < 2 * (genusFF K Cbar.functionField : ℤ) +
      (Nat.card (M.openBoundaryPlaces jbar) : ℤ) - 2 := by
    rw [← hGen, ← hCard]
    omega
  exact openCurveIso_eq_of_fullAbelianAction_eq_of_hyperbolic M jbar x hNum g y I J
    (hI.trans hb.symm) (hJ.trans hb.symm) tI tJ hmaps

end AnabelianGeometry.ArithmeticIsomorphisms
