/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.TameSigmaAbFaithfulness
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithfulness.SigmaEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint

/-!
# Full Sigma tame faithfulness at every original geometric base point

The actual fibre-functor comparison transports the established full Sigma property. Neither
the curve, its tame-cover category, nor Sigma is changed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The original tame hyperbolic group is Sigma-ab-faithful at every geometric
base point, retaining the full original Sigma and arbitrary base characteristic. -/
theorem isSigmaAbFaithful_tame_fundamentalGroup_open_hyperbolic_any_point
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    (hhyperbolic : 0 <
      2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (sigma : Set ℕ) (hsigma : ∃ p : ℕ, p.Prime ∧ p ∈ sigma ∧ IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ X) :
    IsSigmaAbFaithful sigma (Aut (Tame.tameFiber M.toBase j geom)) := by
  let η := X.genericExtensionMorphism (SeparableClosure X.functionField)
  obtain ⟨t⟩ := FiniteEtale.nonempty_fiber_iso geom η
  exact IsSigmaAbFaithful.of_continuousMulEquiv (Tame.tameBasepointChange M.toBase j t)
    (isSigmaAbFaithful_tame_fundamentalGroup_open_hyperbolic
      M j hboundary hhyperbolic sigma hsigma)

end AnabelianGeometry
