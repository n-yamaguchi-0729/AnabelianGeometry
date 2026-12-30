/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.BaseChange.ProperGeometricallyConnectedBaseChangeToBase
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.IrreducibleIdentityComponentIndex
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmoothOfRelativeDimension
public import Nyll.JacobianVarieties.Picard.Deformation.CurveModelFinrankCotangentSpaceZeroSectionEqGenusFF
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut

/-! # Smooth relative dimension of the Jacobian of a curve model -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

open AlgebraicCurve

namespace AlgebraicCurve.CurveModel

private theorem irreducibleSpace_of_connectedSpace
  (K : Type u) [Field K] [IsAlgClosed K] {G : Scheme.{u}}
    {f : G ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType f] [QuasiCompact f] (L :
      RelativeGroupLaw K f)
    [ConnectedSpace G] : IrreducibleSpace G := by
  obtain ⟨H, i, _, _, _, irr, range, _⟩ :=
    RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
      K L
  have onto : Function.Surjective i := Set.range_eq_univ.mp
    (range.trans (PreconnectedSpace.connectedComponent_eq_univ _))
  exact onto.irreducibleSpace i.continuous

theorem smoothOfRelativeDimension_genusFF_of_representsRelSubPic
    (K : Type u) [Field K] [IsAlgClosed K] (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (D : RelativePic0Designation K M.toBase)
    (h : RepresentsRelSubPic M.toBase s (algEquivZeroCut M.toBase s) D) :
    SmoothOfRelativeDimension (genusFF K F) D.toBase := by
  have : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  obtain ⟨smooth, proper, connected⟩ := h.fieldGeometry
  have : ConnectedSpace D.P := GeometricallyConnected.connectedSpace_of_subsingleton
    (f := D.toBase)
  have : IrreducibleSpace D.P := irreducibleSpace_of_connectedSpace K
    (h.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s))
  exact smoothOfRelativeDimension_of_finrank_cotangentSpace_eq D.toBase D.zeroSection
    D.zeroSection_toBase _
    (CurveModel.finrank_cotangentSpace_zeroSection_eq_genusFF_of_representsRelSubPic K F hfg M s D
      h)

end AlgebraicCurve.CurveModel
