/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.CyclicDeckH1Reduction

/-!
# One actual intermediate cover for an entire coefficient tower

The cyclic subgroup of the given deck transformation selects the intermediate cover before a
coefficient index is chosen. Hence every prime-power level uses the same intermediate curve
and the same degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace EtaleFundamentalGroups.Cohomology

/-- A deck transformation trivial on a family of finite coefficient systems gives one
nontrivial cyclic intermediate cover whose entire deck group is trivial on every level. -/
theorem exists_cyclicIntermediate_of_finiteH1FamilyTrivial
    {S : Scheme} [ConnectedSpace S] (A : FiniteEtale S) [IsGalois A]
    [ConnectedSpace A.left]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left)
    (σ : Aut A) (hσne : σ ≠ 1)
    {ι : Type*} (C : ι → AddCommGrpCat.{0}) [∀ i, Finite (C i)]
    (hσ : ∀ i c, constantCohomologyPullback σ.asIso.hom.left (C i) 1 c = c) :
    ∃ (B : FiniteEtale S) (_ : ConnectedSpace B.left) (f : A ⟶ B),
      CategoryTheory.PreGaloisCategory.IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left) ∧
      (∃ ρ : Aut (FiniteEtale.mk f.left), ρ ≠ 1) ∧
      (∀ i (τ : Aut (FiniteEtale.mk f.left)) c,
        constantCohomologyPullback τ.asIso.hom.left (C i) 1 c = c) := by
  obtain ⟨B, hB, f, hG, hdeck, hrel⟩ :=
    FiniteEtale.exists_intermediate_finiteEtale_of_deckSubgroup A geom
      (Subgroup.zpowers (MulOpposite.op σ))
  have hf : σ.asIso.hom ≫ f = f :=
    (hdeck σ).mpr (Subgroup.mem_zpowers (MulOpposite.op σ))
  let e : A.left ≅ A.left :=
    (FiniteEtale.forget S ⋙ Over.forget S).mapIso σ.asIso
  have hef : e.hom ≫ f.left = f.left :=
    congrArg (fun k : A ⟶ B => k.left) hf
  let ρ : Aut (FiniteEtale.mk f.left) :=
    Aut.of (MorphismProperty.Over.isoMk e hef)
  have hρ : ρ ≠ 1 := by
    intro h
    apply hσne
    apply Aut.ext
    apply Iso.ext
    apply MorphismProperty.Over.Hom.ext
    exact congrArg (fun t : Aut (FiniteEtale.mk f.left) => t.asIso.hom.left) h
  refine ⟨B, hB, f, hG, ⟨ρ, hρ⟩, ?_⟩
  intro i τ c
  obtain ⟨τ', heq, hτ'⟩ := hrel τ
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hτ'
  have hm' := congrArg MulOpposite.unop hm
  simp only [MulOpposite.unop_zpow, MulOpposite.unop_op] at hm'
  have hmem : τ' ∈ Subgroup.zpowers σ := by
    rw [← hm']
    exact Subgroup.zpow_mem (Subgroup.zpowers σ) (Subgroup.mem_zpowers σ) m
  rw [← heq]
  exact constantFiniteH1Pullback_eq_self_of_mem_deck_zpowers A geom (C i) σ τ' (hσ i) hmem c

end EtaleFundamentalGroups.Cohomology
