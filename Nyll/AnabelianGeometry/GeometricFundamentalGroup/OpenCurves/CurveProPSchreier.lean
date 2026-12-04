/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurvePrimeCharacterComparison
public import Nyll.ProCGroups.ProP.ProPCharacterSchreier
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.OpenCoverH1Numerics
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality

/-!
# Constructing the actual free pro-p source of a punctured characteristic-zero curve

Every normal open subgroup of the maximal pro-p quotient comes from an actual pointed Galois
cover. Its prime-character count is computed by the existing étale H¹ comparison and
Riemann--Hurwitz theorem. The converse Schreier theorem then constructs the free source and
its isomorphism with the original quotient. No curve K(pi,1), H² vanishing, or free
presentation is supplied as an extra hypothesis.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale
open ProCGroups ProCGroups.ProC ProCGroups.FreeProC
open ClassFieldTower.ProP

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- The actual maximal pro-p quotient of a punctured characteristic-zero curve
has a constructed free source of the geometric rank. -/
theorem exists_freeProPSource_curve_of_maximalQuotient
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (p : ℕ) [Fact p.Prime]
    {Q : Type 1} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (π : Aut (fiber xi) →ₜ* Q)
    (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom) :
    ∃ sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{1, 1}
        (FiniteGroupClass.pGroup p),
      Cardinal.mk sourceData.basis =
        ((2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1) : ℕ) : Cardinal) ∧
      Nonempty (sourceData.carrier ≃ₜ* Q) := by
  classical
  let d := 2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1)
  have hp : IsUnit (p : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hchars : Nat.card (Q →ₜ* Multiplicative (ZMod p)) = p ^ d := by
    rw [natCard_prime_characters_of_maximalProP p π hπ,
      natCard_prime_characters_eq_finiteH1 K p hp xi]
    exact natCard_finiteH1_eq_pow_genus_boundary M j ⟨p, (Fact.out : p.Prime).pos⟩ xi
  apply exists_freeProPSource_of_openNormal_prime_character_card
    hπ.hasOpenNormalBasisInClass d hchars
  intro U
  let H : OpenNormalSubgroup (Aut (fiber xi)) :=
    { toSubgroup := U.toSubgroup.comap π.toMonoidHom
      isOpen' := U.toOpenSubgroup.isOpen.preimage π.continuous_toFun }
  let : CompactSpace U.toSubgroup :=
    isCompact_iff_compactSpace.mp U.toOpenSubgroup.isClosed.isCompact
  let : CompactSpace H.toSubgroup :=
    isCompact_iff_compactSpace.mp H.toOpenSubgroup.isClosed.isCompact
  let πU := ContinuousMonoidHom.restrictPreimage π U.toSubgroup
  have hπU : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) πU.toMonoidHom :=
    hπ.restrictPreimage (FiniteGroupClass.pGroup_fullFormation p) π U.toSubgroup
  have hindex : H.toSubgroup.index = U.toSubgroup.index :=
    U.toSubgroup.index_comap_of_surjective hπ.surjective_π
  obtain ⟨W, hW, xiW, hxiW, eW, hdegree, _⟩ :=
    exists_galoisCover_lift_fundamentalGroup_equiv_openNormal_compatible xi H
  let : IsGalois W := hW
  let : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  obtain ⟨q, hqcard, hqnum⟩ :=
    exists_openCover_finiteH1_exponent M j hboundary W
      ⟨p, (Fact.out : p.Prime).pos⟩ xi xiW hxiW
  have hcovercard : Nat.card (U.toSubgroup →ₜ* Multiplicative (ZMod p)) = p ^ q := by
    calc
      _ = Nat.card (H.toSubgroup →ₜ* Multiplicative (ZMod p)) :=
        natCard_prime_characters_of_maximalProP p πU hπU
      _ = Nat.card (Aut (fiber xiW) →ₜ* Multiplicative (ZMod p)) :=
        Nat.card_congr (WeightFiltration.characterPullback
          (T := Multiplicative (ZMod p)) eW).toEquiv
      _ = _ := (natCard_prime_characters_eq_finiteH1 K p hp xiW).trans hqcard
  have hr : 0 < Nat.card (M.openBoundaryPlaces j) := by
    let : Fintype (M.openBoundaryPlaces j) := (M.openBoundaryPlaces_finite j).fintype
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr hboundary.to_subtype
  have hd : (d : ℤ) - 1 =
      2 * (genusFF K F : ℤ) + Nat.card (M.openBoundaryPlaces j) - 2 := by
    dsimp only [d]
    omega
  rw [hdegree, hindex, ← hd] at hqnum
  have hq : q = _root_.ReidemeisterSchreier.Schreier.rankTransform d U.toSubgroup.index := by
    by_cases hd0 : d = 0
    · rw [hd0] at hqnum
      simp only [Nat.cast_zero, zero_sub, mul_neg_one] at hqnum
      have hn : 0 < U.toSubgroup.index :=
        Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := U.toSubgroup))
      rw [hd0, _root_.ReidemeisterSchreier.Schreier.rankTransform_zero_left]
      omega
    · rw [_root_.ReidemeisterSchreier.Schreier.rankTransform_eq_one_add hd0]
      have hds : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
      rw [hds] at hqnum
      have heq : (q : ℤ) = ((1 + U.toSubgroup.index * (d - 1) : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        omega
      exact_mod_cast heq
  rw [hcovercard, hq]

/-- The original residual quotient has the free pro-p presentation
constructed from actual covers. -/
theorem exists_freeProPSource_curve
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (M : CurveModel K F)
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (hboundary : (M.openBoundaryPlaces j).Nonempty)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
    (p : ℕ) [Fact p.Prime] :
    ∃ sourceData : EpimorphicallyFreeProCGroupOnConvergingSetData.{1, 1}
        (FiniteGroupClass.pGroup p),
      Cardinal.mk sourceData.basis =
        ((2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1) : ℕ) : Cardinal) ∧
      Nonempty (sourceData.carrier ≃ₜ*
        (Aut (fiber xi) ⧸ proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi)))) := by
  let R := proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))
  let : IsClosed (R : Set (Aut (fiber xi))) := proCResidualCore_isClosed _ _
  let : TotallyDisconnectedSpace (Aut (fiber xi) ⧸ R) :=
    totallyDisconnectedSpace_quotient_closedNormal R (proCResidualCore_isClosed _ _)
  let π : Aut (fiber xi) →ₜ* Aut (fiber xi) ⧸ R := ContinuousMonoidHom.quotientMk R
  have hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation p)
      (FiniteGroupClass.pGroup_hereditary p)
  exact exists_freeProPSource_curve_of_maximalQuotient M j hboundary xi p π hπ

end AnabelianGeometry.GeometricFundamentalGroup
