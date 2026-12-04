/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.SmallBoundaryCharacters
public import Nyll.ProCGroups.Abelian.RootsOfUnityCharacterCriterion

/-! # Full abelianization across an open boundary of size at most one -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale NeronModelInfra
open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups ProCGroups.Abelian ProCGroups.Duality

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral

/-- In characteristic zero, removing at most one point leaves the full
geometric abelianization unchanged. The equivalence is the original map
induced by the open immersion. -/
theorem exists_compactificationAbelianEquiv_of_boundaryCard_le_one
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F) (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hb : Nat.card (M.openBoundaryPlaces j) ≤ 1)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X) :
    ∃ E : TopologicalAbelianization (π₁ᵉᵗ(x)) ≃ₜ*
        TopologicalAbelianization (π₁ᵉᵗ(x ≫ j)),
      ∀ z, E z = TopologicalAbelianization.map (fundamentalGroupHom j x) z := by
  let G := π₁ᵉᵗ(x)
  let H := π₁ᵉᵗ(x ≫ j)
  let f := fundamentalGroupHom j x
  let A := TopologicalAbelianization G
  let B := TopologicalAbelianization H
  let F := TopologicalAbelianization.map f
  let : TotallyDisconnectedSpace A := totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)
  let : TotallyDisconnectedSpace B := totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator H) (Subgroup.isClosed_closedCommutator H)
  suffices h : ∀ n : ℕ+, let _ : TopologicalSpace (rootsOfUnity (n : ℕ) K) := ⊥
      let _ : DiscreteTopology (rootsOfUnity (n : ℕ) K) := ⟨rfl⟩
      Function.Bijective (F.compLeft (rootsOfUnity (n : ℕ) K)) by
    exact ⟨equivOfBijectiveRootsOfUnityPullback K F h, fun _ => rfl⟩
  intro n hTop hDisc
  let μ := rootsOfUnity (n : ℕ) K
  have hn : IsUnit ((n : ℕ) : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.ne_zero)
  have hExt (χ : G →ₜ* μ) : ∃! ψ : H →ₜ* μ, ψ.comp f = χ :=
    existsUnique_compactificationCharacter_of_boundaryCard_le_one M ε j hj hb n hn x χ
  constructor
  · intro ψ ψ' heq
    let χ := ψ.comp (TopologicalAbelianization.mkₜ H)
    obtain ⟨η, _, hη⟩ := hExt (χ.comp f)
    have hψ : χ = η := hη χ rfl
    have hψ' : (ψ'.comp (TopologicalAbelianization.mkₜ H)).comp f = χ.comp f := by
      apply DFunLike.ext
      intro z
      exact (DFunLike.congr_fun heq (TopologicalAbelianization.mk G z)).symm
    have hagree := hψ.trans (hη _ hψ').symm
    apply DFunLike.ext
    intro z
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk H z
    exact DFunLike.congr_fun hagree w
  · intro χ
    obtain ⟨ψ, hψ, _⟩ := hExt (χ.comp (TopologicalAbelianization.mkₜ G))
    refine ⟨TopologicalAbelianization.lift ψ, ?_⟩
    apply DFunLike.ext
    intro z
    obtain ⟨w, rfl⟩ := TopologicalAbelianization.surjective_mk G z
    exact DFunLike.congr_fun hψ w

end AnabelianGeometry.WeightFiltration
