module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.TameSigmaBasepointFaithfulness
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperSigmaAbFaithfulness
public import Nyll.EtaleFundamentalGroups.Tame.EmptyBoundaryTameComparison
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.ZeroBoundaryTypeTest

/-!
# Full Sigma faithfulness for every original hyperbolic tame curve

The actual proper compactification isomorphism handles empty boundary. The punctured case
uses the original all-open-subgroup theorem. The conclusion retains the entire original
Sigma and every base point.
-/

public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) {X : Scheme}
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]

/-- The actual tame hyperbolic curve group is full-Sigma-ab-faithful,
including empty boundary and every original geometric base point. -/
theorem isSigmaAbFaithful_tame_fundamentalGroup_hyperbolic
    (hh : 0 < 2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (sigma : Set ℕ) (hsigma : ∃ p : ℕ, p.Prime ∧ p ∈ sigma ∧ IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ X) :
    IsSigmaAbFaithful sigma (π₁ᵗ(M.toBase, j, geom)) := by
  classical
  by_cases hb : (M.openBoundaryPlaces j).Nonempty
  · exact isSigmaAbFaithful_tame_fundamentalGroup_open_hyperbolic_any_point
      M j hb hh sigma hsigma geom
  · have he : M.openBoundaryPlaces j = ∅ := Set.not_nonempty_iff_eq_empty.mp hb
    have hc : (M.openBoundaryPlaces_finite j).toFinset.card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext x
      simp only [Set.Finite.mem_toFinset, he, Set.mem_empty_iff_false, Finset.notMem_empty]
    have hg : 2 ≤ genusFF K F := by omega
    have hr : Nat.card (M.openBoundaryPlaces j) = 0 :=
      (Nat.card_eq_card_finite_toFinset (M.openBoundaryPlaces_finite j)).trans hc
    have : IsCurveOver K F := isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
      M.toBase M.ffEquiv M.ffEquiv_algebraMap
    have : IsIso j := isIso_of_openBoundary_card_eq_zero M j hr
    have : (FiniteEtale.pullback j).IsEquivalence := by
      unfold AlgebraicGeometry.FiniteEtale.pullback
      infer_instance
    let eP := FiniteEtale.fundamentalGroupEquivOfPullbackEquivalence j geom
    let eT := tameProjectionEquivOfSurjectiveOpen M.toBase j j.homeomorph.surjective geom
    exact IsSigmaAbFaithful.of_continuousMulEquiv (eT.symm.trans eP)
      (isSigmaAbFaithful_fundamentalGroup_proper_hyperbolic
        M hg sigma hsigma (geom ≫ j))

end AnabelianGeometry
