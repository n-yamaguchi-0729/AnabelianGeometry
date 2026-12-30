/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
import StacksFrontier.Topology.Dimension.DimensionLEOne

/-!
# Finite compl of isOpen

The complement of an open subset of a curve is finite when the open contains the generic point.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Models.Proofs.Finite_compl_of_isOpen

universe u

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

theorem _root_.AlgebraicCurve.finite_compl_of_isOpen
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c] [QuasiCompact c]
    (U : C.Opens) (hU : (U : Set C).Nonempty) :
    ((U : Set C)ᶜ).Finite := by
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  have : IsNoetherian C := ⟨⟩
  have hdim : topologicalKrullDim C ≤ 1 :=
    SmoothOfRelativeDimension.topologicalKrullDim_le c 1
  apply Stacks.Topology.Dimension.finite_of_isClosed_of_ne_univ hdim U.isOpen.isClosed_compl
  obtain ⟨x, hx⟩ := hU
  exact fun h => (show x ∈ (U : Set C)ᶜ from h.symm ▸ Set.mem_univ x) hx
end AlgebraicCurves.Models.Proofs.Finite_compl_of_isOpen
end ProofImplementation

attribute [-instance]
  AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv
  AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv
  AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring
  AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv
  AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral
  AlgebraicCurve.CurveModel.smooth
attribute [-simp] AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single
  AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring
  AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap
  AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply
  AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul
  AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec
  AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero
  AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.CurveModel.mk.injEq
  AlgebraicCurve.CurveModel.mk.sizeOf_spec
