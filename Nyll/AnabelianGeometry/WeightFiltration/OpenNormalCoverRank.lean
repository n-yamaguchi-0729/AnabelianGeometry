/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.AbelianProPTransport
public import Nyll.AnabelianGeometry.WeightFiltration.CyclicCovers.CyclicCoverRank
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalFundamentalGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The type-test ranks of the original open subgroup

The existing pointed Galois correspondence identifies the actual subgroup with the cover's
fundamental group. Thus the rank formula applies to every open normal subgroup of index p,
independently of a chosen presentation of its cyclic quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

local instance openNormal_compactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (U : OpenNormalSubgroup G) : CompactSpace U.toSubgroup :=
  isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact

/-- The actual index-p open subgroup of a proper curve group has the first rank in the type
test. -/
theorem proper_openNormal_index_prime_finrank
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 1 ≤ genusFF K F)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ M.C)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    (U : OpenNormalSubgroup (π₁ᵉᵗ(xi))) (hindex : U.toSubgroup.index = p) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p U.toSubgroup)) =
      2 + 2 * p * (genusFF K F - 1) := by
  obtain ⟨W, hW, xiW, _, e, hdegree, _⟩ :=
    FiniteEtale.exists_galoisCover_lift_fundamentalGroup_equiv_openNormal_compatible xi U
  let : IsGalois W := hW
  exact (AbelianProPQuotient.finrank_eq_of_continuousMulEquiv p (H := U.toSubgroup) e).symm.trans
    (proper_cyclic_cover_finrank M hg W xi xiW p hp (hdegree.trans hindex))

/-- The actual index-p open subgroup of a once-punctured curve group has the
second rank in the type test; no deck-group identification is assumed. -/
theorem one_boundary_openNormal_index_prime_finrank
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F)
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    (hg : 1 ≤ genusFF K F)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hr : Nat.card (M.openBoundaryPlaces j) = 1)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (U : OpenNormalSubgroup (π₁ᵉᵗ(xi))) (hindex : U.toSubgroup.index = p) :
    Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p U.toSubgroup)) =
      1 + p * (2 * genusFF K F - 1) := by
  classical
  obtain ⟨W, hW, xiW, _, e, hdegree, _⟩ :=
    FiniteEtale.exists_galoisCover_lift_fundamentalGroup_equiv_openNormal_compatible xi U
  let : IsGalois W := hW
  let w : (FiniteEtale.fiber xi).obj W := Classical.choice inferInstance
  have hcard : Nat.card (Aut W) = p :=
    (Nat.card_congr (evaluationEquivOfIsGalois (FiniteEtale.fiber xi) W w)).trans
      (hdegree.trans hindex)
  have hcardop : Nat.card (Aut W)ᵐᵒᵖ = p :=
    (Nat.card_congr MulOpposite.opEquiv.symm).trans hcard
  let : NeZero (p : K) := ⟨hp.ne_zero⟩
  have hroots : Nat.card (Multiplicative (Additive (rootsOfUnity p K))) = p :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity K p
  let eW : (Aut W)ᵐᵒᵖ ≃* Multiplicative (Additive (rootsOfUnity p K)) :=
    mulEquivOfPrimeCardEq hcardop hroots
  exact (AbelianProPQuotient.finrank_eq_of_continuousMulEquiv p (H := U.toSubgroup) e).symm.trans
    (one_boundary_cyclic_cover_finrank M ε hg j hj hr p hp W xi xiW w eW)

end AnabelianGeometry.WeightFiltration
