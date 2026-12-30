module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.GeometricMixedTorsion
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.AbTorsionFreeEquivalence
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProperCurves.ProperSigmaAbFaithfulness
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.TameSigmaBasepointFaithfulness
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup

/-!
# The original mixed-Sigma center in characteristic zero

The original curve supplies both ab-torsion-freeness and Sigma-ab-faithfulness. The
mixed-quotient theorem then proves torsion-freeness and trivial center. Sigma is unchanged.
Positive-characteristic torsion remains a separate endpoint.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry

/-- The proper characteristic-zero case of the original mixed-Sigma theorem. -/
theorem proper_curve_mixedSigma_torsionFree_centerFree_charZero
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 2 ≤ genusFF K F)
    (sigma : Set ℕ) (hsigma : ∃ p : ℕ, p.Prime ∧ p ∈ sigma ∧ IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ M.C) :
    IsTorsionFreeGroup (MixedAbelianProSigma.Quotient
        (G := Aut (FiniteEtale.fiber geom)) sigma) ∧
      Subgroup.center (MixedAbelianProSigma.Quotient
        (G := Aut (FiniteEtale.fiber geom)) sigma) = ⊥ := by
  let G := ProfiniteGrp.of (Aut (FiniteEtale.fiber geom))
  have hG := isAbTorsionFree_fundamentalGroup_proper_curve M geom
  exact ⟨MixedAbelianProSigma.isTorsionFreeGroup_quotient_of_isAbTorsionFree sigma G hG,
    MixedAbelianProSigma.center_eq_bot_quotient_of_isAbTorsionFree_of_isSigmaAbFaithful
      sigma G hG (isSigmaAbFaithful_fundamentalGroup_proper_hyperbolic M hg sigma hsigma geom)⟩

/-- The actual tame mixed-Sigma quotient of a punctured hyperbolic curve has
trivial center and no torsion in characteristic zero, with no faithfulness premise. -/
theorem open_tame_curve_mixedSigma_torsionFree_centerFree_charZero
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (M : CurveModel K F) {X : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hb : (M.openBoundaryPlaces j).Nonempty)
    (hh : 0 < 2 * (genusFF K F : ℤ) + (M.openBoundaryPlaces_finite j).toFinset.card - 2)
    (sigma : Set ℕ) (hsigma : ∃ p : ℕ, p.Prime ∧ p ∈ sigma ∧ IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (geom : Spec (.of Ω) ⟶ X) :
    IsTorsionFreeGroup (MixedAbelianProSigma.Quotient
        (G := Aut (Tame.tameFiber M.toBase j geom)) sigma) ∧
      Subgroup.center (MixedAbelianProSigma.Quotient
        (G := Aut (Tame.tameFiber M.toBase j geom)) sigma) = ⊥ := by
  let G := ProfiniteGrp.of (Aut (Tame.tameFiber M.toBase j geom))
  have hG : IsAbTorsionFree G := IsAbTorsionFree.of_continuousMulEquiv
    (Tame.tameProjectionEquivOfCharZero M.toBase j geom).symm
    (isAbTorsionFree_fundamentalGroup_open_curve M j hb geom)
  exact ⟨MixedAbelianProSigma.isTorsionFreeGroup_quotient_of_isAbTorsionFree sigma G hG,
    MixedAbelianProSigma.center_eq_bot_quotient_of_isAbTorsionFree_of_isSigmaAbFaithful
      sigma G hG (isSigmaAbFaithful_tame_fundamentalGroup_open_hyperbolic_any_point
        M j hb hh sigma hsigma geom)⟩

end AnabelianGeometry
