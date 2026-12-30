/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Abelian.AbelianProPCharacterBasis
public import Nyll.ProCGroups.Abelian.CharacterFixedQuotients
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison

/-!
# Actual curve pro-p abelianizations have their geometric p-adic rank

The finite H1 formula is transported through the actual character comparison and
maximal-quotient universal property. The general character criterion constructs the p-adic
presentation, without a finite-generation or torsion-free hypothesis. This works in every
characteristic with p invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open EtaleFundamentalGroups.Cohomology

namespace AnabelianGeometry.GeometricFundamentalGroup

/-- All continuous cyclic p-power character counts of the actual maximal abelian pro-p
curve group have the geometric exponent, in arbitrary characteristic. -/
theorem natCard_abelianProP_curve_characters
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) (n : ℕ) :
    Nat.card (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi)) →ₜ*
      Multiplicative (ZMod (p ^ n))) =
        (p ^ n) ^ (2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1)) := by
  let : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let : NeZero ((p ^ n : ℕ) : K) := ⟨by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hp.ne_zero⟩
  let C := AddCommGrpCat.of (Additive (rootsOfUnity (p ^ n) K))
  let : TopologicalSpace (Multiplicative C) := ⊥
  let : DiscreteTopology (Multiplicative C) := ⟨rfl⟩
  let e : Multiplicative C ≃* Multiplicative (ZMod (p ^ n)) :=
    mulEquivOfCyclicCardEq (by
      change Nat.card (rootsOfUnity (p ^ n) K) = Nat.card (ZMod (p ^ n))
      rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.card_zmod])
  let ec : Multiplicative C →ₜ* Multiplicative (ZMod (p ^ n)) :=
    ⟨e.toMonoidHom, continuous_of_discreteTopology⟩
  let ei : Multiplicative (ZMod (p ^ n)) →ₜ* Multiplicative C :=
    ⟨e.symm.toMonoidHom, continuous_of_discreteTopology⟩
  let E : (Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative C) ≃
      (Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative (ZMod (p ^ n))) :=
    { toFun χ := ec.comp χ
      invFun χ := ei.comp χ
      left_inv χ := by
        apply ContinuousMonoidHom.ext
        intro g
        exact e.symm_apply_apply (χ g)
      right_inv χ := by
        apply ContinuousMonoidHom.ext
        intro g
        exact e.apply_symm_apply (χ g) }
  calc
    _ = Nat.card (Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative (ZMod (p ^ n))) :=
      Nat.card_congr {
        toFun χ := χ.comp (AbelianProPQuotient.mk p _)
        invFun χ := AbelianProPQuotient.liftPrimePowerCharacter p n χ
        left_inv χ := by
          apply ContinuousMonoidHom.ext
          intro a
          obtain ⟨g, rfl⟩ := AbelianProPQuotient.surjective_mk p _ a
          rfl
        right_inv χ := by
          apply ContinuousMonoidHom.ext
          intro g
          rfl }
    _ = Nat.card (Sheaf.H.{0}
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj C) 1) :=
      (Nat.card_congr ((finiteH1CharacterEquiv C xi).toEquiv.trans
        (Additive.toMul.trans E))).symm
    _ = _ := natCard_finiteH1_eq_pow_genus_boundary_of_isUnit M j
      ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos _⟩
      (by
        change IsUnit ((p ^ n : ℕ) : K)
        rw [Nat.cast_pow]
        exact hp.pow n) xi

/-- Actual geometric pro-p abelianization is a finite p-adic product of rank
2g + max(r−1,0); all geometric and group-theoretic inputs are supplied. -/
theorem exists_padicProductEquiv_abelianProP_curve
    {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (M : CurveModel K F) {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    ∃ s : Finset (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi))),
      s.card = 2 * genusFF K F + (Nat.card (M.openBoundaryPlaces j) - 1) ∧
        Nonempty (AbelianProPQuotient p (Aut (FiniteEtale.fiber xi)) ≃ₜ*
          (s → ULift.{1} (Multiplicative ℤ_[p]))) :=
  exists_padicProductEquiv_of_character_card
    (AbelianProPQuotient.hasOpenNormalBasisInClass p _) _
    (natCard_abelianProP_curve_characters M j p hp xi)

end AnabelianGeometry.GeometricFundamentalGroup
