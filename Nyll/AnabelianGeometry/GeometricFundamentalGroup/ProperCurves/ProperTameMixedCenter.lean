module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperCurveAbTorsionFree
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperTameSigmaFaithfulness
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbTorsionFreeEquivalence

/-!
# The proper actual tame mixed-Sigma theorem in every characteristic

The comparison is the original tame restriction, proved bijective from the empty boundary.
Both group-theoretic inputs come from the original curve.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The actual tame group of a proper hyperbolic curve has a torsion-free,
center-free mixed quotient for the unchanged full Sigma. -/
theorem proper_tame_curve_mixedSigma_torsionFree_centerFree
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 2 ≤ genusFF K F)
    (sigma : Set ℕ) (hsigma : ∃ p : ℕ, p.Prime ∧ p ∈ sigma ∧ IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ M.C) :
    IsTorsionFreeGroup (MixedAbelianProSigma.Quotient
        (G := Aut (Tame.tameFiber M.toBase (𝟙 M.C) geom)) sigma) ∧
      Subgroup.center (MixedAbelianProSigma.Quotient
        (G := Aut (Tame.tameFiber M.toBase (𝟙 M.C) geom)) sigma) = ⊥ := by
  let E := Tame.tameProjectionEquivOfSurjectiveOpen M.toBase (𝟙 M.C)
    (fun x => ⟨x, rfl⟩) geom
  let G := ProfiniteGrp.of (Aut (Tame.tameFiber M.toBase (𝟙 M.C) geom))
  have hG : IsAbTorsionFree G := IsAbTorsionFree.of_continuousMulEquiv E.symm
    (isAbTorsionFree_fundamentalGroup_proper_curve_allChar M geom)
  have hfaith : IsSigmaAbFaithful sigma G := IsSigmaAbFaithful.of_continuousMulEquiv E.symm
    (isSigmaAbFaithful_fundamentalGroup_proper_hyperbolic M hg sigma hsigma geom)
  exact ⟨MixedAbelianProSigma.isTorsionFreeGroup_quotient_of_isAbTorsionFree sigma G hG,
    MixedAbelianProSigma.center_eq_bot_quotient_of_isAbTorsionFree_of_isSigmaAbFaithful
      sigma G hG hfaith⟩

end AnabelianGeometry
