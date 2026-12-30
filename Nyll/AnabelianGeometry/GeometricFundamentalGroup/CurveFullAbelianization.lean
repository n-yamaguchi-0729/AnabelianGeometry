/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveH1Cardinality
public import Nyll.ProCGroups.Abelian.RootsOfUnityCharacterCriterion
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison

/-! # Finite cyclic characters and the full geometric abelianization -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve EtaleFundamentalGroups.Cohomology
open ProCGroups ProCGroups.Abelian ProCGroups.Duality

namespace AnabelianGeometry.GeometricFundamentalGroup

universe u

/-- In characteristic zero the counts on the full geometric abelianization
are available for every finite cyclic order. -/
theorem natCard_abelianCurve_rootsOfUnityCharacters
    {k F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
    (M : CurveModel k F) {U : Scheme.{u}} [IsIntegral U] [CompactSpace U]
    (j : U ⟶ M.C) [IsOpenImmersion j] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ U) (n : ℕ+) :
    let _ : TopologicalSpace (rootsOfUnity (n : ℕ) k) := ⊥
    let _ : DiscreteTopology (rootsOfUnity (n : ℕ) k) := ⟨rfl⟩
    Nat.card (TopologicalAbelianization π₁ᵉᵗ(x) →ₜ* rootsOfUnity (n : ℕ) k) =
      (n : ℕ) ^ (2 * genusFF k F + (Nat.card (M.openBoundaryPlaces j) - 1)) := by
  intro t h
  let A := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) k))
  let _ : TopologicalSpace (Multiplicative A) := ⊥
  let _ : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  have hu : IsUnit ((n : ℕ) : k) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt n.pos))
  let e := (finiteH1CharacterEquiv A x).toEquiv.trans Additive.toMul
  exact (Nat.card_congr (TopologicalAbelianization.homEquiv π₁ᵉᵗ(x)
    (rootsOfUnity (n : ℕ) k))).trans ((Nat.card_congr e).symm.trans
      (natCard_finiteH1_eq_pow_genus_boundary_of_isUnit M j n hu x))

/-- A surjection between the actual geometric fundamental groups of smooth
curves of identical type identifies their full abelianizations. -/
theorem injective_abelianizationMap_of_curve_type
    {k K F L : Type u}
    [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K] [CharZero k] [CharZero K]
    [Field F] [Field L] [Algebra k F] [Algebra K L]
    (M : CurveModel k F) (N : CurveModel K L)
    {U V : Scheme.{u}} [IsIntegral U] [IsIntegral V] [CompactSpace U] [CompactSpace V]
    (i : U ⟶ M.C) (j : V ⟶ N.C) [IsOpenImmersion i] [IsOpenImmersion j]
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ V)
    (f : π₁ᵉᵗ(x) →ₜ* π₁ᵉᵗ(y)) (hf : Function.Surjective f)
    (hg : genusFF k F = genusFF K L)
    (hr : Nat.card (M.openBoundaryPlaces i) = Nat.card (N.openBoundaryPlaces j)) :
    Function.Injective (TopologicalAbelianization.map f) := by
  let P := TopologicalAbelianization π₁ᵉᵗ(x)
  let Q := TopologicalAbelianization π₁ᵉᵗ(y)
  let _ : TotallyDisconnectedSpace P := totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator π₁ᵉᵗ(x)) (Subgroup.isClosed_closedCommutator _)
  let _ : TotallyDisconnectedSpace Q := totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator π₁ᵉᵗ(y)) (Subgroup.isClosed_closedCommutator _)
  let a : P →ₜ* Q := TopologicalAbelianization.map f
  have ha : Function.Surjective a :=
    TopologicalAbelianization.surjective_map_of_surjective f hf
  have hbij (n : ℕ+) :
      let _ : TopologicalSpace (rootsOfUnity (n : ℕ) k) := ⊥
      let _ : DiscreteTopology (rootsOfUnity (n : ℕ) k) := ⟨rfl⟩
      Function.Bijective (a.compLeft (rootsOfUnity (n : ℕ) k)) := by
    intro t h
    let A := rootsOfUnity (n : ℕ) k
    let B := rootsOfUnity (n : ℕ) K
    let _ : TopologicalSpace B := ⊥
    let _ : DiscreteTopology B := ⟨rfl⟩
    let _ : NeZero (n : ℕ) := ⟨Nat.ne_of_gt n.pos⟩
    let e : A ≃* B := mulEquivOfCyclicCardEq
      ((HasEnoughRootsOfUnity.natCard_rootsOfUnity k (n : ℕ)).trans
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity K (n : ℕ)).symm)
    let E : A ≃ₜ* B :=
      { toMulEquiv := e
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    let eQ : (Q →ₜ* A) ≃ (Q →ₜ* B) :=
      { toFun := fun χ => (ContinuousMonoidHom.ofClass E).comp χ
        invFun := fun χ => (ContinuousMonoidHom.ofClass E.symm).comp χ
        left_inv := fun χ => ContinuousMonoidHom.ext fun g => E.symm_apply_apply (χ g)
        right_inv := fun χ => ContinuousMonoidHom.ext fun g => E.apply_symm_apply (χ g) }
    have h₁ := natCard_abelianCurve_rootsOfUnityCharacters M i x n
    have h₂ := natCard_abelianCurve_rootsOfUnityCharacters N j y n
    have hP : Nat.card (P →ₜ* A) =
        (n : ℕ) ^ (2 * genusFF k F + (Nat.card (M.openBoundaryPlaces i) - 1)) := h₁
    have hQ : Nat.card (Q →ₜ* B) =
        (n : ℕ) ^ (2 * genusFF K L + (Nat.card (N.openBoundaryPlaces j) - 1)) := h₂
    let _ : Finite (P →ₜ* A) := Nat.finite_of_card_ne_zero
      (hP.symm ▸ pow_ne_zero _ (Nat.ne_of_gt n.pos))
    have hCard : Nat.card (Q →ₜ* A) = Nat.card (P →ₜ* A) :=
      (Nat.card_congr eQ).trans (hQ.trans (by rw [hP, hg, hr]))
    have hInj : Function.Injective (a.compLeft A) := by
      intro χ ψ hχ
      apply ContinuousMonoidHom.ext
      intro y₀
      obtain ⟨x₀, rfl⟩ := ha y₀
      exact DFunLike.congr_fun hχ x₀
    exact hInj.bijective_of_nat_card_le hCard.ge
  let e := equivOfBijectiveRootsOfUnityPullback k a hbij
  exact e.injective

end AnabelianGeometry.GeometricFundamentalGroup
