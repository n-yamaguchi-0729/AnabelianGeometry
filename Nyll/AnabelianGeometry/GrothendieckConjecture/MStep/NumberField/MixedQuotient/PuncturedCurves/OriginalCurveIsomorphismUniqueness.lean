/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianActionDescent
public import Nyll.AlgebraicCurves.Models.Construction.LiteralArithmeticCurveModel
public import Nyll.EtaleFundamentalGroups.FiniteEtale.FiniteField.CoefficientPullback
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundaryNonempty
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity

/-! # Uniqueness from the full abelian action of the literal geometric curve -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AlgebraicCurve CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open ProCGroups.Abelian AnabelianGeometry.FiniteField

namespace AnabelianGeometry.ArithmeticIsomorphisms

private theorem natCard_boundaryPlaces_eq_complement
    {K F : Type} [Field K] [Field F] [Algebra K F]
    (M : CurveModel K F) {U : Scheme} [Nonempty U] (j : U ⟶ M.C) [IsOpenImmersion j] :
    Nat.card (M.openBoundaryPlaces j) = Nat.card ((Set.range j)ᶜ : Set M.C) := by
  let d := (M.openBoundaryIdeal j).subschemeι
  have hd : Set.range d = (Set.range j)ᶜ := M.range_openBoundaryIdeal_subschemeι j
  rw [M.natCard_openBoundaryPlaces_eq_of_closed_complement j d hd, ← hd]
  exact Nat.card_congr (Equiv.ofInjective d d.injective)

/-- The literal geometric open admits a hyperbolic curve model with the
original coefficient projection and the actual omitted places. -/
theorem exists_hyperbolicCurveModel_of_literalGeometricOpen
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {C X : Scheme} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : X ⟶ C) [IsOpenImmersion j]
    [Nonempty (pullback (Spec.algebraMap k K) (j ≫ c) : Scheme)] :
    let b := Spec.algebraMap k K
    2 < 2 * SmoothProperCurve.geometricGenus k c +
      Nat.card ((Set.range (coefficientModelMap b c j))ᶜ : Set ↥(pullback b c : Scheme)) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : IsCurveOver K F)
      (M : CurveModel K F) (jbar : pullback b (j ≫ c) ⟶ M.C),
      IsOpenImmersion jbar ∧ jbar ≫ M.toBase = pullback.fst b (j ≫ c) ∧
      2 < 2 * genusFF K F + Nat.card (M.openBoundaryPlaces jbar) := by
  intro b hHyper
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton c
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
  let M : CurveModel K Cbar.functionField := literalCurveModel cbar
  let : IsCurveOver K Cbar.functionField := (literalCurveModel_functionField_properties cbar).1
  have : IsOpenImmersion (show pullback b (j ≫ c) ⟶ M.C from jbar) := hOpen
  refine ⟨Cbar.functionField, inferInstance, inferInstance, inferInstance,
    M, jbar, hOpen, pullback.lift_fst _ _ _, ?_⟩
  have hGen : SmoothProperCurve.geometricGenus k c = genusFF K Cbar.functionField :=
    geometricGenus_eq_genusFF_coefficientPullback k K c
  rw [← hGen, natCard_boundaryPlaces_eq_complement M jbar]
  exact hHyper

/-- A coefficient-linear isomorphism of the original open curves is determined
by its action on the entire literal geometric abelianization. -/
theorem originalSchemeIso_eq_of_literalGeometricAbelianAction_eq
    {k K Ω Λ : Type} [Field k] [Field K] [Algebra k K] [CharZero K] [IsAlgClosed K]
    [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    {C X Y : Scheme} (c : C ⟶ Spec (.of k)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (j : X ⟶ C) [IsOpenImmersion j] (g : Y ⟶ Spec (.of k)) :
    let f := j ≫ c
    let b := Spec.algebraMap k K
    let U := (pullback b f : Scheme)
    let V := (pullback b g : Scheme)
    ∀ (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V) (I J : X ≅ Y)
      (hI : I.hom ≫ g = f) (hJ : J.hom ≫ g = f)
      (A : TopologicalAbelianization (Aut (fiber x)) → TopologicalAbelianization (Aut (fiber y))),
    let Ibar := coefficientBaseChangeSchemeIso b f g I hI
    let Jbar := coefficientBaseChangeSchemeIso b f g J hJ
    ∀ (tI : fiber (x ≫ Ibar.hom) ≅ fiber y) (tJ : fiber (x ≫ Jbar.hom) ≅ fiber y),
      2 < 2 * SmoothProperCurve.geometricGenus k c +
        Nat.card ((Set.range (coefficientModelMap b c j))ᶜ : Set ↥(pullback b c : Scheme)) →
      (∀ z, geometricAbelianMap x y Ibar.hom tI z = A z) →
      (∀ z, geometricAbelianMap x y Jbar.hom tJ z = A z) → I = J := by
  intro f b U V x y I J hI hJ A Ibar Jbar tI tJ hHyper hAI hAJ
  have : Nonempty U := ⟨x (IsLocalRing.closedPoint Ω)⟩
  obtain ⟨F, hF, hKF, hCurve, M, jbar, hOpen, hb, hNum⟩ :=
    exists_hyperbolicCurveModel_of_literalGeometricOpen k K c j hHyper
  exact originalSchemeIso_eq_of_geometricAbelianAction_eq
    k K f g M jbar hb hNum x y I J hI hJ A tI tJ hAI hAJ

end AnabelianGeometry.ArithmeticIsomorphisms
