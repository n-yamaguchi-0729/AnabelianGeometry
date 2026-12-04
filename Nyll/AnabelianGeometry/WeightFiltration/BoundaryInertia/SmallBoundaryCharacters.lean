/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.CurveTypeNumerics
public import Nyll.EtaleFundamentalGroups.Cohomology.H1CharacterPullback
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison

/-!
# Actual cyclic characters descend across zero or one boundary point

The already proved bijection on actual finite H1 is transported through its existing natural
character comparison. Thus the compactification character is constructed, not assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve NeronModelInfra
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Cohomology

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] CurveModel.isIntegral

/-- Every actual invertible finite cyclic character extends uniquely to the compactification
when the boundary has at most one point, in arbitrary characteristic. -/
theorem existsUnique_compactificationCharacter_of_boundaryCard_le_one
    {K F : Type} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    (M : CurveModel K F)
    (ε : SchemeHomOver (𝟙 (Spec (.of K))) M.toBase)
    {X : Scheme} [IsIntegral X] [CompactSpace X]
    (j : X ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hb : Nat.card (M.openBoundaryPlaces j) ≤ 1)
    (n : ℕ+) (hn : IsUnit ((n : ℕ) : K))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X) :
    let C := AddCommGrpCat.of (Additive (rootsOfUnity (n : ℕ) K))
    let : TopologicalSpace (Multiplicative C) := ⊥
    ∀ χ : Aut (FiniteEtale.fiber xi) →ₜ* Multiplicative C,
      ∃! ψ : Aut (FiniteEtale.fiber (xi ≫ j)) →ₜ* Multiplicative C,
        ψ.comp (FiniteEtale.fundamentalGroupHom j xi) = χ := by
  intro C topC χ
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hpull := compactificationFiniteH1Pullback_bijective_of_boundaryCard_le_one
    M ε n j hj hn xi hb
  obtain ⟨x, hx⟩ := h1Character_surjective C xi χ
  obtain ⟨y, hy⟩ := hpull.surjective x
  have hψ : (h1Character C (xi ≫ j) y).comp (FiniteEtale.fundamentalGroupHom j xi) = χ :=
    (h1Character_schemePullback j C xi y).trans
      ((congrArg (h1Character C xi) hy).trans hx)
  refine ⟨h1Character C (xi ≫ j) y, hψ, ?_⟩
  intro ψ hψ'
  obtain ⟨y', hy'⟩ := h1Character_surjective C (xi ≫ j) ψ
  have heq : y' = y := by
    apply hpull.injective
    apply h1Character_injective C xi
    rw [← h1Character_schemePullback j C xi y',
      ← h1Character_schemePullback j C xi y, hy', hψ', hψ]
  exact hy'.symm.trans (congrArg (h1Character C (xi ≫ j)) heq)

end AnabelianGeometry.WeightFiltration
