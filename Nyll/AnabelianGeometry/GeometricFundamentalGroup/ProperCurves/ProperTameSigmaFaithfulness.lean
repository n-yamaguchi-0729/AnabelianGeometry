/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Pi1.Tame.EmptyBoundaryTameComparison
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperSigmaAbFaithfulness
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.Faithfulness.SigmaEquivalence

/-!
# Full Sigma ab-faithfulness of the actual proper tame group

For the actual identity compactification, the empty-boundary comparison is the original tame
projection. The proper geometric faithfulness theorem therefore applies to the original tame
group in every characteristic.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The actual proper tame hyperbolic curve group is full-Sigma-ab-faithful,
with all open subgroups and every original geometric base point. -/
theorem isSigmaAbFaithful_tame_fundamentalGroup_proper_hyperbolic
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 2 ≤ genusFF K F)
    (sigma : Set ℕ) (hsigma : ∃ p : ℕ, p.Prime ∧ p ∈ sigma ∧ IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ M.C) :
    IsSigmaAbFaithful sigma (Aut (Tame.tameFiber M.toBase (𝟙 M.C) geom)) := by
  let e := Tame.tameProjectionEquivOfSurjectiveOpen M.toBase (𝟙 M.C)
    (fun x => ⟨x, rfl⟩) geom
  exact IsSigmaAbFaithful.of_continuousMulEquiv e.symm
    (isSigmaAbFaithful_fundamentalGroup_proper_hyperbolic M hg sigma hsigma geom)

end AnabelianGeometry
