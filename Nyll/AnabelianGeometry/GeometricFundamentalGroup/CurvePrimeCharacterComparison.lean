/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ProPrimePowerCover
public import Nyll.ProCGroups.ProP.H1GeneratorRank

/-!
# Prime characters of the actual maximal pro-p curve quotient

The maximal-quotient universal property preserves prime characters. The existing finite
étale H¹ comparison and the actual cyclic roots of unity identify their cardinality with
geometric H¹. These statements do not require finite generation or a free-group
presentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open ProCGroups ProCGroups.ProC
open EtaleFundamentalGroups.Cohomology

namespace ClassFieldTower.ProP

universe u

/-- The actual maximal pro-p quotient preserves the number of prime characters. -/
theorem natCard_prime_characters_of_maximalProP
    (p : ℕ) [Fact p.Prime]
    {G Q : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (π : G →ₜ* Q) (hπ : IsMaximalProCQuotient (FiniteGroupClass.pGroup p) π.toMonoidHom) :
    Nat.card (Q →ₜ* Multiplicative (ZMod p)) =
      Nat.card (G →ₜ* Multiplicative (ZMod p)) := by
  let liftC : Multiplicative (ZMod p) →ₜ* ULift.{u} (Multiplicative (ZMod p)) :=
    ⟨{ toFun := ULift.up, map_one' := rfl, map_mul' := fun _ _ => rfl },
      continuous_uliftUp⟩
  let lowerC : ULift.{u} (Multiplicative (ZMod p)) →ₜ* Multiplicative (ZMod p) :=
    ⟨MulEquiv.ulift.toMonoidHom, continuous_uliftDown⟩
  have hC : HasPGroupOpenNormalBasis p (ULift.{u} (Multiplicative (ZMod p))) :=
    HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed
      ⟨inferInstance, IsPGroup.of_card (n := 1) (by
        simp only [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_multiplicative,
          ZMod.card, pow_one])⟩
  let f := fun χ : Q →ₜ* Multiplicative (ZMod p) => χ.comp π
  have hf : Function.Bijective f := by
    constructor
    · intro χ ψ heq
      apply ContinuousMonoidHom.ext
      intro q
      obtain ⟨g, rfl⟩ := hπ.surjective_π q
      exact DFunLike.congr_fun heq g
    · intro χ
      obtain ⟨ψ, hψ, _⟩ := hπ.existsUnique_lift hC
        (liftC.comp χ).toMonoidHom (liftC.comp χ).continuous_toFun
      refine ⟨lowerC.comp ⟨ψ, hψ.1⟩, ?_⟩
      apply ContinuousMonoidHom.ext
      intro g
      exact congrArg lowerC (DFunLike.congr_fun hψ.2 g)
  exact Nat.card_congr (Equiv.ofBijective f hf)

end ClassFieldTower.ProP

namespace AnabelianGeometry.GeometricFundamentalGroup

/-- Prime characters of the actual curve fundamental group are its finite étale H¹ classes. -/
theorem natCard_prime_characters_eq_finiteH1
    (K : Type) [Field K] [IsAlgClosed K]
    {X : Scheme} [ConnectedSpace X]
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    Nat.card (Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative (ZMod p)) =
      Nat.card (Sheaf.H.{0}
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj
          (AddCommGrpCat.of (Additive (rootsOfUnity p K)))) 1) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : NeZero (p : K) := ⟨hp.ne_zero⟩
  let C := AddCommGrpCat.of (Additive (rootsOfUnity p K))
  let : TopologicalSpace (Multiplicative C) := ⊥
  let : DiscreteTopology (Multiplicative C) := ⟨rfl⟩
  let e : Multiplicative C ≃* Multiplicative (ZMod p) :=
    mulEquivOfCyclicCardEq (by
      change Nat.card (rootsOfUnity p K) = Nat.card (ZMod p)
      rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.card_zmod])
  let ec : Multiplicative C →ₜ* Multiplicative (ZMod p) :=
    ⟨e.toMonoidHom, continuous_of_discreteTopology⟩
  let ei : Multiplicative (ZMod p) →ₜ* Multiplicative C :=
    ⟨e.symm.toMonoidHom, continuous_of_discreteTopology⟩
  let E : (Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative C) ≃
      (Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative (ZMod p)) :=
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
  exact (Nat.card_congr ((finiteH1CharacterEquiv C xi).toEquiv.trans
    (Additive.toMul.trans E))).symm

end AnabelianGeometry.GeometricFundamentalGroup
