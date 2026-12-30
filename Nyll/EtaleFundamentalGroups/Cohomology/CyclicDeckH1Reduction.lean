/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.DeckIntermediateScheme
public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1DeckKernel
public import Mathlib.CategoryTheory.Endomorphism

/-! # Actual cyclic intermediate cover for a kernel element of deck H¹ action

This is a reduction by contradiction: a nonidentity kernel element would
produce an actual nontrivial relative Galois cover whose whole deck group
acts trivially. The intermediate scheme and all action comparisons are
constructed, rather than required as hypotheses.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace EtaleFundamentalGroups.Cohomology

/-- The cyclic intermediate cover depends only on the deck transformation.
It works simultaneously for every finite coefficient group on which the
transformation acts trivially in degree one. -/
theorem exists_cyclicIntermediate_preserving_finiteH1Triviality
    {S : Scheme} [ConnectedSpace S] (A : FiniteEtale S) [IsGalois A]
    [ConnectedSpace A.left]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left)
    (σ : Aut A) (hσne : σ ≠ 1) :
    ∃ (B : FiniteEtale S) (_ : ConnectedSpace B.left) (f : A ⟶ B),
      CategoryTheory.PreGaloisCategory.IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left) ∧
      (∃ ρ : Aut (FiniteEtale.mk f.left), ρ ≠ 1) ∧
      (∀ (C : AddCommGrpCat.{0}) [Finite C],
        (∀ c, constantCohomologyPullback σ.asIso.hom.left C 1 c = c) →
        ∀ (τ : Aut (FiniteEtale.mk f.left)) c,
          constantCohomologyPullback τ.asIso.hom.left C 1 c = c) := by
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
  intro C hC hσ τ c
  obtain ⟨τ', heq, hτ'⟩ := hrel τ
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hτ'
  have hm' := congrArg MulOpposite.unop hm
  simp only [MulOpposite.unop_zpow, MulOpposite.unop_op] at hm'
  rw [← heq]
  exact constantFiniteH1Pullback_eq_self_of_mem_deck_zpowers A geom C σ τ' hσ
    (Subgroup.mem_zpowers_iff.mpr ⟨m, hm'⟩) c

/-- A nonidentity element in the actual H¹ deck kernel yields an actual
nontrivial cyclic intermediate Galois cover with wholly trivial H¹ action. -/
theorem exists_cyclicIntermediate_of_allFiniteH1Trivial
    {S : Scheme} [ConnectedSpace S] (A : FiniteEtale S) [IsGalois A]
    [ConnectedSpace A.left]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left)
    (σ : Aut A) (hσne : σ ≠ 1)
    (hσ : ∀ (C : AddCommGrpCat.{0}) [Finite C] c,
      constantCohomologyPullback σ.asIso.hom.left C 1 c = c) :
    ∃ (B : FiniteEtale S) (_ : ConnectedSpace B.left) (f : A ⟶ B),
      CategoryTheory.PreGaloisCategory.IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left) ∧
      (∃ ρ : Aut (FiniteEtale.mk f.left), ρ ≠ 1) ∧
      (∀ (C : AddCommGrpCat.{0}) [Finite C] (τ : Aut (FiniteEtale.mk f.left)) c,
        constantCohomologyPullback τ.asIso.hom.left C 1 c = c) := by
  obtain ⟨B, hB, f, hG, hρ, h⟩ :=
    exists_cyclicIntermediate_preserving_finiteH1Triviality A geom σ hσne
  refine ⟨B, hB, f, hG, hρ, ?_⟩
  intro C hC
  exact h C (hσ C)

end EtaleFundamentalGroups.Cohomology
