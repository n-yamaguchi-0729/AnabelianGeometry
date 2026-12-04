module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurvePrimeToCharTorsion
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.TamePreimageCharacters
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.AbelianActions.TameAbelianProPComparison
public import Nyll.EtaleFundamentalGroups.GaloisCovers.PerfectOpenCoverSquare
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenSubgroupFundamentalGroup

/-!
# Prime-to-characteristic torsion for every original tame open subgroup

The original etale preimage is the group of a constructed connected cover. Its original
compactification supplies the computed torsion-free primary quotient. The native
wild-character theorem proves that the actual map to the given tame subgroup preserves that
quotient. No tame-cover group identification or torsion-freeness-of-quotients assertion is
assumed.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.ProC ProCGroups.Abelian

namespace AnabelianGeometry

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  (M : CurveModel K F) {X : Scheme}
  [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
  (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]

local notation "η" => X.genericExtensionMorphism (SeparableClosure X.functionField)

/-- Every actual tame open subgroup has torsion-free abelian pro-p quotient
at every invertible prime, proved from its original connected etale cover. -/
theorem isMulTorsionFree_tame_openSubgroup_abelianProP_of_isUnit
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    (H : OpenSubgroup (π₁ᵗ(M.toBase, j, η))) :
    IsMulTorsionFree (AbelianProPQuotient p H.toSubgroup) := by
  have : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let f := tameProjection M.toBase j η
  let P := H.comap f.toMonoidHom f.continuous_toFun
  obtain ⟨B, hB, y, _, e, _⟩ :=
    FiniteEtale.exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup η P
  have : ConnectedSpace B.left := hB
  have : IsConnected B := FiniteEtale.isConnected_of_connectedSpace_left B
  have : IsIntegral B.left := isIntegral_left_of_isConnected_finiteEtale B
  have : IsFiniteEtale B.hom := B.prop
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace
    (show B.left ⟶ X from B.hom)
  let cB : B.left ⟶ Spec (.of K) := B.hom ≫ j ≫ M.toBase
  let : Algebra K B.left.functionField := (baseToFunctionField cB).toAlgebra
  obtain ⟨N, _, k, _, _, hk, _, _⟩ :=
    exists_open_cover_curveModel_square_boundary_of_perfectField M j B
  have : IsOpenImmersion k := hk
  have : IsMulTorsionFree (AbelianProPQuotient p (Aut (FiniteEtale.fiber y))) :=
    GeometricFundamentalGroup.isMulTorsionFree_abelianProP_curve_of_isUnit N k p hp y
  let eP : Aut (FiniteEtale.fiber y) ≃ₜ* H.toSubgroup.comap f.toMonoidHom := by
    change Aut (FiniteEtale.fiber y) ≃ₜ* P
    exact e
  let q : Aut (FiniteEtale.fiber y) →ₜ* H.toSubgroup :=
    (ContinuousMonoidHom.restrictPreimage f H.toSubgroup).comp
      (eP : Aut (FiniteEtale.fiber y) →ₜ* H.toSubgroup.comap f.toMonoidHom)
  have hq : Function.Surjective q :=
    (ContinuousMonoidHom.restrictPreimage_surjective f
      (tameProjection_surjective M.toBase j η) H.toSubgroup).comp eP.surjective
  let χ : H.toSubgroup.comap f.toMonoidHom →ₜ*
      AbelianProPQuotient p (Aut (FiniteEtale.fiber y)) :=
    (AbelianProPQuotient.mk p _).comp
      (eP.symm : H.toSubgroup.comap f.toMonoidHom →ₜ* Aut (FiniteEtale.fiber y))
  have hker : q.toMonoidHom.ker ≤
      AbelianProPQuotient.kernel p (Aut (FiniteEtale.fiber y)) := by
    intro b hb
    have he : eP b ∈ (ContinuousMonoidHom.restrictPreimage f H.toSubgroup).toMonoidHom.ker :=
      hb
    have hz := tamePreimage_character_kernel_of_isUnit M.toBase j p hp
      H.toSubgroup H.isClosed (AbelianProPQuotient.hasOpenNormalBasisInClass p _) χ he
    change AbelianProPQuotient.mk p _ (eP.symm (eP b)) = 1 at hz
    rw [eP.symm_apply_apply] at hz
    exact hz
  let E := AbelianProPQuotient.equivOfSurjectiveKernelLe p q hq hker
  exact Function.Injective.isMulTorsionFree E.symm.toMulEquiv.toMonoidHom E.symm.injective

/-- Every invertible-prime torsion element of an original tame open
subgroup's full abelianization is trivial. -/
theorem tame_openSubgroup_abelianization_eq_one_of_pow_prime_of_isUnit
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    (H : OpenSubgroup (π₁ᵗ(M.toBase, j, η)))
    (a : TopologicalAbelianization H.toSubgroup) (ha : a ^ p = 1) : a = 1 := by
  have : CompactSpace H.toSubgroup := H.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  have : TotallyDisconnectedSpace (TopologicalAbelianization H.toSubgroup) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator H.toSubgroup) (Subgroup.isClosed_closedCommutator _)
  have : IsMulTorsionFree (AbelianProPQuotient p H.toSubgroup) :=
    isMulTorsionFree_tame_openSubgroup_abelianProP_of_isUnit M j p hp H
  apply eq_one_of_prime_torsion_of_primaryQuotient_eq_one a ha
  let q := QuotientGroup.mk'
    (proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization H.toSubgroup))
  apply (pow_eq_one_iff_left (Fact.out : p.Prime).ne_zero).mp
  change q a ^ p = 1
  rw [← map_pow, ha, map_one]

end AnabelianGeometry
