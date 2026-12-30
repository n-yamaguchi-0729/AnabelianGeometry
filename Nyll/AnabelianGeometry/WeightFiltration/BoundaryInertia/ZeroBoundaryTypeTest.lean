module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.TameTypeTest
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualQuotientTransport

/-!
# The zero-boundary branch for an arbitrary compactification immersion

The absence of boundary makes the original immersion an isomorphism. Transporting the chosen
subgroup through this actual isomorphism reduces its rank to the proper case. No replacement
of the chosen cyclic quotient is involved.
-/

public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups ProCGroups.ProC ProCGroups.Abelian EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

local instance zeroBoundary_openNormal_compactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (U : OpenNormalSubgroup G) : CompactSpace U.toSubgroup :=
  isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact

/-- The full geometric group of any zero-boundary open has the proper rank test. -/
theorem zero_boundary_openNormal_index_prime_finrank
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (hr : Nat.card (M.openBoundaryPlaces j) = 0)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    (U : OpenNormalSubgroup (π₁ᵉᵗ(xi))) (hindex : U.toSubgroup.index = p) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p U.toSubgroup)) =
      2 + 2 * p * (genusFF K F - 1) := by
  have : IsIso j := isIso_of_openBoundary_card_eq_zero M j hr
  have : (FiniteEtale.pullback j).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  let e := FiniteEtale.fundamentalGroupEquivOfPullbackEquivalence j xi
  let V : OpenNormalSubgroup (π₁ᵉᵗ(xi ≫ j)) :=
    { toOpenSubgroup :=
        { toSubgroup := U.toSubgroup.map e.toMulEquiv.toMonoidHom
          isOpen' := e.toHomeomorph.isOpenMap _ U.toOpenSubgroup.isOpen }
      isNormal' := U.isNormal'.map e.toMulEquiv.toMonoidHom e.surjective }
  have hV : V.toSubgroup.index = p :=
    (U.toSubgroup.index_map_equiv e.toMulEquiv).trans hindex
  have : CompactSpace V.toSubgroup :=
    isCompact_iff_compactSpace.mp V.toOpenSubgroup.isClosed.isCompact
  let E : U.toSubgroup ≃ₜ* V.toSubgroup := subgroupMapContinuousMulEquiv e U.toSubgroup
  exact (AbelianProPQuotient.finrank_eq_of_continuousMulEquiv p
    (H := V.toSubgroup) E).trans
    (proper_openNormal_index_prime_finrank M hg (xi ≫ j) p hp V hV)

/-- The actual tame group retains the zero-boundary rank formula for every chosen quotient. -/
theorem zero_boundary_tame_openNormal_index_prime_finrank
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (hr : Nat.card (M.openBoundaryPlaces j) = 0)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K)) :
    let Ω := SeparableClosure X.functionField
    let xi := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
      X.fromSpecStalk (genericPoint X)
    ∀ (U : OpenNormalSubgroup (π₁ᵗ(M.toBase, j, xi))), U.toSubgroup.index = p →
      Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p U.toSubgroup)) =
        2 + 2 * p * (genusFF K F - 1) := by
  intro Ω xi U hindex
  let f := tameProjection M.toBase j xi
  let V := ProCGroups.OpenNormalSubgroup.comap f.toMonoidHom f.continuous_toFun U
  have hV : V.toSubgroup.index = p :=
    (U.toSubgroup.index_comap_of_surjective
      (tameProjection_surjective M.toBase j xi)).trans hindex
  have : CompactSpace (U.toSubgroup.comap f.toMonoidHom) :=
    isCompact_iff_compactSpace.mp
      (U.toOpenSubgroup.isClosed.preimage f.continuous_toFun).isCompact
  let e : AbelianProPQuotient p V.toSubgroup ≃ₜ*
      AbelianProPQuotient p U.toSubgroup :=
    tamePreimageAbelianProPEquivOfIsUnit M.toBase j p hp U.toSubgroup
      U.toOpenSubgroup.isClosed
  let E : Additive (AbelianProPQuotient p V.toSubgroup) ≃ₗ[ℤ_[p]]
      Additive (AbelianProPQuotient p U.toSubgroup) :=
    LinearEquiv.ofBijective
      (continuousHom_padicLinearMap p (AbelianProPQuotient.hasOpenNormalBasisInClass p _)
        (AbelianProPQuotient.hasOpenNormalBasisInClass p _)
        (ContinuousMonoidHom.ofClass e)) e.bijective
  exact E.finrank_eq.symm.trans
    (zero_boundary_openNormal_index_prime_finrank M hg j hr xi p hp V hV)

end AnabelianGeometry.WeightFiltration
