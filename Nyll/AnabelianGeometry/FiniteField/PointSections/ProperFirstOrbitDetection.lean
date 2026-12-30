/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.PointSections.PositiveGenusFirstCoverOrbits
public import Nyll.EtaleFundamentalGroups.GeometricFiber.MatchedFiberArithmeticCoverTransport
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverProjectionOrbits
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisNaturality
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.EtaleFundamentalGroups.Inertia.OpenProperNormalizationAction
public import Mathlib.Algebra.Algebra.Tower

/-! # The first quotient of the compactification detects geometric orbits in positive genus -/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale TopologicalSpace
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

universe u

variable (k κ Ω : Type u) [Field k] [Finite k] [Field κ] [Field Ω]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X] [IsIntegral U] [IsNormalIntegral U]
  (c : X ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  [GeometricallyIntegral c] (j : U ⟶ X) [IsOpenImmersion j]
  [Algebra X.functionField U.functionField] [Algebra X.functionField Ω]
  [Algebra U.functionField Ω] [IsScalarTower X.functionField U.functionField Ω]
  [IsSepClosure X.functionField Ω] [IsSepClosure U.functionField Ω] [IsSepClosed Ω]

local notation "η" => U.genericExtensionMorphism Ω
local notation "ξX" => X.genericExtensionMorphism Ω
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) η
local notation "πX" => arithmeticFundamentalGroupHom k κ (𝟙 X ≫ c) ξX
local notation "P" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π))
local notation "Q" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πX))

/-- In positive genus, the original decomposition images on the first
quotient of the compactification determine the full geometric orbits of
the normalization points, including their residue embeddings. -/
theorem geometricOrbit_eq_of_proper_first_stabilizers
    (hg : 0 < SmoothProperCurve.geometricGenus k c)
    (hfield : Function.Surjective (algebraMap X.functionField U.functionField))
    (h : η ≫ j = ξX) (r : P →* Q)
    (hr : ∀ δ, r (arithmeticFirstMk (π).toMonoidHom.ker δ) =
      arithmeticFirstMk (πX).toMonoidHom.ker (pointedFundamentalGroupHom j η ξX h δ))
    (x y : FirstCoverNormalizationPoint j Ω π)
    (hx : IsClosed ({firstCoverNormalizationBase j Ω π x} : Set X))
    (hy : IsClosed ({firstCoverNormalizationBase j Ω π y} : Set X))
    (hD : (MulAction.stabilizer P x).map r = (MulAction.stabilizer P y).map r) :
    firstCoverGeometricNormalizationOrbit j Ω π x =
      firstCoverGeometricNormalizationOrbit j Ω π y := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian c
  have : GeometricallyConnected (𝟙 X ≫ c) := by
    rw [Category.id_comp]
    exact AlgebraicGeometry.geometricallyConnected_of_geometricallyIrreducible c
  let s (σ : Gal(Ω/U.functionField)) := σ.restrictScalars X.functionField
  have hs : Function.Surjective s := fun τ => ⟨AlgEquiv.extendScalarsOfSurjective hfield τ, rfl⟩
  have hfirst (σ : Gal(Ω/U.functionField)) :
      r (firstNormalizationGaloisMap Ω π σ) = firstNormalizationGaloisMap Ω πX (s σ) := by
    have hn := pointedFundamentalGroupHom_fieldSource_eq_absoluteGenericGalois
      U.functionField Ω j (U.fromSpecStalk (genericPoint U)) h σ
    have ha := DFunLike.congr_fun
      (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U Ω) σ
    exact (hr (absoluteGenericGaloisToFundamentalGroup U Ω σ)).trans
      (congrArg (arithmeticFirstMk (πX).toMonoidHom.ker)
        ((congrArg (pointedFundamentalGroupHom j η ξX h) ha).trans hn))
  have hmark (g : P) : arithmeticFirstProjection πX (r g) = arithmeticFirstProjection π g := by
    obtain ⟨δ, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (π).toMonoidHom.ker) g
    have hπ (t : π₁ᵉᵗ(ξX)) : πX t = arithmeticFundamentalGroupHom k κ c ξX t := by
      rw [Category.id_comp]
    exact (congrArg (arithmeticFirstProjection πX) (hr δ)).trans
      ((hπ _).trans (arithmeticFundamentalGroupHom_pointed_comp k κ j c η ξX h δ))
  let _ := openGenericNormalizationPointAction j Ω
  let _ := openGenericNormalizationPointAction (𝟙 X) Ω
  obtain ⟨N, hbase, hN⟩ := exists_openProper_normalization_action j Ω h
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  obtain ⟨w, rfl⟩ := Quotient.exists_rep y
  change (MulAction.stabilizer P (firstCoverNormalizationPointMk j Ω π z)).map r =
    (MulAction.stabilizer P (firstCoverNormalizationPointMk j Ω π w)).map r at hD
  rw [firstCoverNormalizationPoint_stabilizer, firstCoverNormalizationPoint_stabilizer] at hD
  refine geometricOrbit_eq_of_projected_stabilizer_eq s hs N hN
    (firstNormalizationGaloisMap Ω π) (firstNormalizationGaloisMap Ω πX) r hfirst
    (arithmeticFirstProjection π).toMonoidHom (arithmeticFirstProjection πX).toMonoidHom
    hmark z w hD ?_
  intro hst
  apply firstCoverGeometricNormalizationOrbit_eq_of_stabilizer_eq_of_genus_pos
    k κ Ω c (𝟙 X) hg (N z) (N w)
  · rw [hbase]
    exact hx
  · rw [hbase]
    exact hy
  · exact (firstCoverNormalizationPoint_stabilizer (𝟙 X) Ω πX (N z)).trans
      (hst.trans (firstCoverNormalizationPoint_stabilizer (𝟙 X) Ω πX (N w)).symm)

end AnabelianGeometry.FiniteField
