/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Nyll.AbelianVarieties.Basic
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawOpensDiagonalDifferenceExtension
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawExtension
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.CompEqOpenImmersion
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-! # Extension from an open subscheme to an abelian variety -/

public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open GoodReductionJacobian.RelativeGroupLaw

universe u

namespace AlgebraicGeometry

private theorem small_stalk {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (g : X ⟶ Spec (CommRingCat.of k)) [Smooth g] (x : X)
    (bound : ringKrullDim (X.presheaf.stalk x) ≤ 1) : ValuationRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := Ring.krullDimLE_iff.mpr bound
  have crit := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (X.presheaf.stalk x)).out 4 2
  apply crit.mp
  refine ⟨(Smooth.isDomain_and_isIntegrallyClosed_stalk_of_field
      g x).2, ?_⟩
  intro P ne prime
  exact IsLocalRing.eq_maximalIdeal (prime.isMaximal_of_ne_bot ne)

theorem exists_comp_eq_of_isOpenImmersion_of_abelianSchemePropertyBundle
    {k : Type u} [Field k] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of k))
    [Smooth g] [IsSeparated g] [QuasiCompact g] [IrreducibleSpace X]
    {A : Scheme.{u}} {fA : A ⟶ Spec (CommRingCat.of k)} (hA : AbelianSchemePropertyBundle k fA)
    {U : Scheme.{u}} (u : U ⟶ X) [IsOpenImmersion u] [Nonempty U]
    (φ : U ⟶ A) (hφ : φ ≫ fA = u ≫ g) :
    ∃ ψ : X ⟶ A, ψ ≫ fA = g ∧ u ≫ ψ = φ := by
  have : IsIntegral X := (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr
    ⟨inferInstance, isReduced_of_smooth_of_isAffine g⟩
  have : IsProper fA := hA.proper
  apply extend_from_valuation_locus g fA u φ hφ
  intro V dense covers v over
  obtain ⟨law⟩ := hA.hasGroupLaw
  let sectionV : SchemeHomOver (V.ι ≫ g) fA := ⟨v, over⟩
  obtain ⟨W, difference, diagonal, compatible⟩ :=
    exists_opens_diagonal_difference_extension_of_forall_ringKrullDim_le_one k law g V
      (fun x bound => covers x (small_stalk g x bound)) sectionV
  obtain ⟨ψ, restrict⟩ := exists_extension_of_diagonal_difference_extension_of_dense
    k law g V dense sectionV W difference ⟨diagonal, compatible⟩
  exact ⟨ψ.val, ψ.property, restrict⟩

end AlgebraicGeometry
