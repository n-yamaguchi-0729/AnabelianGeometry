module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameCurveAbTorsionFree
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameHyperbolicSigmaFaithfulness
public import Nyll.ProCGroups.Abelian.SigmaCenterCriterion

/-!
# The original mixed-Sigma curve quotient in positive characteristic

The positive-characteristic declaration is independent of the checked characteristic-zero
declarations in `TameMixedCenterCharZero`. The original curve supplies ab-torsion-freeness
and full Sigma faithfulness. Sigma is unchanged; one of its primes differs from the
specified characteristic.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) {X : Scheme}
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]

/-- The original hyperbolic curve's full mixed-Sigma tame quotient is
torsion-free and center-free in characteristic `p`. -/
theorem tame_curve_mixedSigma_torsionFree_centerFree_charP
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hh : 0 < 2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (sigma : Set ℕ) (hsigma : ∃ ell : ℕ, ell.Prime ∧ ell ∈ sigma ∧ ell ≠ p)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ X) :
    IsTorsionFreeGroup (MixedAbelianProSigma.Quotient
        (G := π₁ᵗ(M.toBase, j, geom)) sigma) ∧
      Subgroup.center (MixedAbelianProSigma.Quotient
        (G := π₁ᵗ(M.toBase, j, geom)) sigma) = ⊥ := by
  let G := ProfiniteGrp.of (π₁ᵗ(M.toBase, j, geom))
  have hsigmaUnit : ∃ ell : ℕ, ell.Prime ∧ ell ∈ sigma ∧ IsUnit (ell : K) := by
    obtain ⟨ell, hell, hmem, hne⟩ := hsigma
    refine ⟨ell, hell, hmem, (CharP.isUnit_natCast_iff (Fact.out : p.Prime)).mpr ?_⟩
    intro hdvd
    exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hell).mp hdvd).symm
  have hG : IsAbTorsionFree G := isAbTorsionFree_tame_fundamentalGroup_any_point M j geom
  exact ⟨MixedAbelianProSigma.isTorsionFreeGroup_quotient_of_isAbTorsionFree sigma G hG,
    MixedAbelianProSigma.center_eq_bot_quotient_of_isAbTorsionFree_of_isSigmaAbFaithful
      sigma G hG (isSigmaAbFaithful_tame_fundamentalGroup_hyperbolic
        M j hh sigma hsigmaUnit geom)⟩

end AnabelianGeometry
