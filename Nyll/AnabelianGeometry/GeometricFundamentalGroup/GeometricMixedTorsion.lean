module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ProCGroups.Abelian.SigmaCenterCriterion
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.OpenCurveTorsionFree
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCurveTorsionFree

/-!
# Torsion-freeness of actual geometric mixed Sigma quotients in characteristic zero

The original curve theorems supply ab-torsion-freeness. No group-theoretic hypothesis is
added to these geometric statements, and Sigma is unrestricted.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory
open ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

/-- Every mixed Sigma quotient of an actual proper geometric curve group is torsion-free
in characteristic zero. The established curve theorem supplies the group hypothesis. -/
theorem isTorsionFreeGroup_mixedSigma_fundamentalGroup_proper_curve
    (sigma : Set ℕ)
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ M.C) :
    IsTorsionFreeGroup
      (MixedAbelianProSigma.Quotient (G := Aut (FiniteEtale.fiber geom)) sigma) :=
  MixedAbelianProSigma.isTorsionFreeGroup_quotient_of_isAbTorsionFree sigma
    (ProfiniteGrp.of (Aut (FiniteEtale.fiber geom)))
    (isAbTorsionFree_fundamentalGroup_proper_curve M geom)

/-- Every mixed Sigma quotient of an actual open geometric curve group is torsion-free
in characteristic zero, without assuming any property of its completed group algebra. -/
theorem isTorsionFreeGroup_mixedSigma_fundamentalGroup_open_curve
    (sigma : Set ℕ)
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hb : (M.openBoundaryPlaces j).Nonempty)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ X) :
    IsTorsionFreeGroup
      (MixedAbelianProSigma.Quotient (G := Aut (FiniteEtale.fiber geom)) sigma) :=
  MixedAbelianProSigma.isTorsionFreeGroup_quotient_of_isAbTorsionFree sigma
    (ProfiniteGrp.of (Aut (FiniteEtale.fiber geom)))
    (isAbTorsionFree_fundamentalGroup_open_curve M j hb geom)

end AnabelianGeometry
