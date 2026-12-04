module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.TameOpenNormalRank
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.TameCurveRank

/-!
# Cyclic quotients and the proper case of the actual tame type test

All maps here use the original tame restriction. A quotient is supplied by positive genus,
while every index-p subgroup satisfies the proper rank test. Together with the one-boundary
theorem this retains the chosen quotient.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups
open ProCGroups ProCGroups.ProC ProCGroups.Abelian EtaleFundamentalGroups.Tame

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth
attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant

local instance tameTypeTest_openNormal_compactSpace
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (U : OpenNormalSubgroup G) : CompactSpace U.toSubgroup :=
  isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact

/-- Positive genus supplies the actual cyclic quotient of the tame abelian pro-p group. -/
theorem exists_surjective_prime_character_tameAbelianProP_curve
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K)) (hg : 1 ≤ genusFF K F)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    ∃ χ : AbelianProPQuotient p (π₁ᵗ(M.toBase, j, xi)) →ₜ* Multiplicative (ZMod p),
      Function.Surjective χ := by
  obtain ⟨χ, hχ⟩ :=
    GeometricFundamentalGroup.exists_surjective_prime_character_abelianProP_curve M j p hp xi hg
  let e := tameAbelianProPEquivOfIsUnit M.toBase j p hp xi
  exact ⟨χ.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm),
    hχ.comp e.symm.surjective⟩

/-- Every chosen index-p subgroup of the proper tame curve group satisfies the r=0 branch of the
rank test. -/
theorem proper_tame_openNormal_index_prime_finrank
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F) (hg : 1 ≤ genusFF K F)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K)) :
    let Ω := SeparableClosure M.C.functionField
    let xi := Spec.map (CommRingCat.ofHom (algebraMap M.C.functionField Ω)) ≫
      M.C.fromSpecStalk (genericPoint M.C)
    ∀ (U : OpenNormalSubgroup (π₁ᵗ(M.toBase, 𝟙 M.C, xi))), U.toSubgroup.index = p →
      Module.finrank ℤ_[p] (Additive (AbelianProPQuotient p U.toSubgroup)) =
        2 + 2 * p * (genusFF K F - 1) := by
  intro Ω xi U hindex
  let f := tameProjection M.toBase (𝟙 M.C) xi
  let V := ProCGroups.OpenNormalSubgroup.comap f.toMonoidHom f.continuous_toFun U
  have hV : V.toSubgroup.index = p :=
    (U.toSubgroup.index_comap_of_surjective
      (tameProjection_surjective M.toBase (𝟙 M.C) xi)).trans hindex
  have : CompactSpace (U.toSubgroup.comap f.toMonoidHom) :=
    isCompact_iff_compactSpace.mp
      (U.toOpenSubgroup.isClosed.preimage f.continuous_toFun).isCompact
  let e : AbelianProPQuotient p V.toSubgroup ≃ₜ*
      AbelianProPQuotient p U.toSubgroup :=
    tamePreimageAbelianProPEquivOfIsUnit M.toBase (𝟙 M.C) p hp U.toSubgroup
    U.toOpenSubgroup.isClosed
  let E : Additive (AbelianProPQuotient p V.toSubgroup) ≃ₗ[ℤ_[p]]
      Additive (AbelianProPQuotient p U.toSubgroup) :=
    LinearEquiv.ofBijective
      (continuousHom_padicLinearMap p (AbelianProPQuotient.hasOpenNormalBasisInClass p _)
        (AbelianProPQuotient.hasOpenNormalBasisInClass p _)
        (ContinuousMonoidHom.toContinuousMonoidHom e)) e.bijective
  exact E.finrank_eq.symm.trans (proper_openNormal_index_prime_finrank M hg xi p hp V hV)

end AnabelianGeometry.WeightFiltration
