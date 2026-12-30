/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurveProPSchreier
public import Nyll.ProCGroups.CrowellExactSequence.Applications.MetabelianCenter
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SolvableQuotientEquivalence

/-!
# The actual curve pro-p metabelian group has trivial center

The actual curve free source is constructed from the geometric H¹ counts of its actual
Galois covers. Transporting its proved center theorem to the original residual pro-p
quotient therefore supplies the geometric claim without assuming a free presentation or
center triviality.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.FiniteEtale ProCGroups ProCGroups.ProC
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.GeometricFundamentalGroup

/-- The actual pro-p metabelian quotient of a punctured characteristic-zero
curve of rank at least two has trivial center. -/
theorem center_eq_bot_curve_proPMetabelian
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hr : 2 ≤ 2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (p : ℕ) [Fact p.Prime] :
    Subgroup.center (MaxSolvQuot
      (Aut (fiber xi) ⧸ proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) 2) =
      ⊥ := by
  obtain ⟨sourceData, hbasis, ⟨e⟩⟩ := exists_freeProPSource_curve M j hboundary xi p
  let E := solvableQuotientContinuousMulEquiv e 2
  rw [← Subgroup.map_center_eq E.toMulEquiv,
    CrowellExactSequence.center_eq_bot_freeProPMetabelian p sourceData hbasis hr,
    Subgroup.map_bot]

end AnabelianGeometry.GeometricFundamentalGroup
