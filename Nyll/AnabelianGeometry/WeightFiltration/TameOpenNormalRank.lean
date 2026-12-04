module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.TameCoverAbelianComparison
public import Nyll.AnabelianGeometry.WeightFiltration.OpenNormalCoverRank

/-!
# The original tame covering subgroup in the one-boundary type test

The full inverse image has the same index and the same actual abelian pro-p quotient.
Applying the étale cover rank to that inverse image proves the formula for the tame subgroup
itself.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups ProCGroups.ProC ProCGroups.Abelian EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

local instance tameOpenNormal_compactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (U : OpenNormalSubgroup G) : CompactSpace U.toSubgroup :=
  isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact

/-- Every index-p open normal subgroup of the actual once-punctured tame
curve group has the prescribed rank, independently of its cyclic quotient. -/
theorem one_boundary_tame_openNormal_index_prime_finrank
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F)
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K)) :
    let Ω := SeparableClosure X.functionField
    let xi := Spec.map (CommRingCat.ofHom (algebraMap X.functionField Ω)) ≫
      X.fromSpecStalk (genericPoint X)
    ∀ (U : OpenNormalSubgroup (π₁ᵗ(M.toBase, j, xi))), U.toSubgroup.index = p →
      Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p U.toSubgroup)) =
        1 + p * (2 * genusFF K F - 1) := by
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
        (ContinuousMonoidHom.toContinuousMonoidHom e)) e.bijective
  exact E.finrank_eq.symm.trans
    (one_boundary_openNormal_index_prime_finrank M ε hg j hj hr p hp xi V hV)

end AnabelianGeometry.WeightFiltration
