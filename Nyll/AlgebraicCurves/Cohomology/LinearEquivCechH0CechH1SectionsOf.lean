/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleDivisorRangeEqLSpaceOn
public import Nyll.AlgebraicCurves.Cohomology.LinearEquivCechH0CechH1SectionsOfRangeEqLSpaceOn
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # A divisor realization with an explicit map on overlap representatives -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicCurve

theorem invertibleSectionsComparison
    {K : Type u} [Field K] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (x : X ⟶ Spec
      (CommRingCat.of K))
    [IsIntegral X] [IsSeparated x] [QuasiCompact x] [SmoothOfRelativeDimension 1 x]
    (h0 : Nonempty 𝒱.U0) (h1 : Nonempty 𝒱.U1)
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    let := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    ∃ D : AlgebraicCurve.Divisor K X.functionField,
      Nonempty ((𝒱.sectionsOf x M).H0 ≃ₗ[K]
        ↥(AlgebraicCurve.cechH0 (AlgebraicCurve.placesOf x 𝒱.U0) (AlgebraicCurve.placesOf x 𝒱.U1)
          D)) ∧
      ∃ (φ : Γ(M, 𝒱.U0 ⊓ 𝒱.U1) →+ (X.functionField : Type u))
        (e : (𝒱.sectionsOf x M).H1 ≃ₗ[K] cechH1 (placesOf x 𝒱.U0) (placesOf x 𝒱.U1) D),
        Function.Injective φ ∧
        ∀ s : (𝒱.sectionsOf x M).M01, ∃ hs : φ s ∈ lSpaceOn (placesOf x 𝒱.U0 ∩ placesOf x 𝒱.U1) D,
          e (Submodule.Quotient.mk s) = Submodule.Quotient.mk ⟨φ s, hs⟩ := by
  intro alg
  obtain ⟨D, f, nat, scalar, inj, image, _⟩ :=
    Scheme.Modules.IsInvertible.exists_divisor_range_eq_lSpaceOn x M hM
  obtain ⟨a, e, formula⟩ := sectionsComparison 𝒱 x h0 h1 M D f nat scalar inj image
  exact ⟨D, a, f (𝒱.U0 ⊓ 𝒱.U1), e, inj _ (nonempty_preirreducible_inter 𝒱.U0.isOpen
    𝒱.U1.isOpen (Set.nonempty_coe_sort.mp h0) (Set.nonempty_coe_sort.mp h1)).to_subtype, formula⟩

theorem nonempty_linearEquiv_cechH0_and_cechH1_sectionsOf
    {K : Type u} [Field K] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (x : X ⟶ Spec
      (CommRingCat.of K))
    [IsIntegral X] [IsSeparated x] [QuasiCompact x] [SmoothOfRelativeDimension 1 x]
    (h0 : Nonempty 𝒱.U0) (h1 : Nonempty 𝒱.U1)
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    let := (AlgebraicCurve.baseToFunctionField x).toAlgebra
    ∃ D : AlgebraicCurve.Divisor K X.functionField,
      Nonempty ((𝒱.sectionsOf x M).H0 ≃ₗ[K]
        ↥(AlgebraicCurve.cechH0 (AlgebraicCurve.placesOf x 𝒱.U0) (AlgebraicCurve.placesOf x 𝒱.U1)
          D)) ∧
      Nonempty ((𝒱.sectionsOf x M).H1 ≃ₗ[K]
        AlgebraicCurve.cechH1 (AlgebraicCurve.placesOf x 𝒱.U0)
          (AlgebraicCurve.placesOf x 𝒱.U1) D) := by
  intro alg
  obtain ⟨D, a, _, e, _⟩ := invertibleSectionsComparison 𝒱 x h0 h1 M hM
  exact ⟨D, a, ⟨e⟩⟩

end AlgebraicCurve
