/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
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
  obtain ⟨B, hB, f, hG, hρ, h⟩ :=
    exists_cyclicIntermediate_preserving_finiteH1Triviality A geom σ hσne
  exact ⟨B, hB, f, hG, hρ, fun i => h (C i) (hσ i)⟩

end EtaleFundamentalGroups.Cohomology
