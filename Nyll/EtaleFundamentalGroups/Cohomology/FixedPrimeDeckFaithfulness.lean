/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.GaloisH1Descent
public import Nyll.EtaleFundamentalGroups.Cohomology.CyclicDeckH1Reduction

/-!
# Transfer bounds for fixed-prime deck faithfulness

Together with the transfer bound from `GaloisH1Descent`, the cyclic intermediate
reduction for one coefficient group supplies the geometric inputs to the fixed-prime
cardinality argument.
-/

@[expose] public section

noncomputable section

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Cohomology

/-- A nonidentity deck transformation acting trivially on one specified finite coefficient
system gives a nontrivial cyclic intermediate cover with wholly trivial action on that system. -/
theorem exists_cyclicIntermediate_of_finiteH1Trivial
    {S : Scheme} [ConnectedSpace S] (A : FiniteEtale S) [IsGalois A]
    [ConnectedSpace A.left]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (geom : Spec (.of Ω) ⟶ A.left)
    (σ : Aut A) (hσne : σ ≠ 1)
    (C : AddCommGrpCat.{0}) [Finite C]
    (hσ : ∀ c,
      constantCohomologyPullback σ.asIso.hom.left C 1 c = c) :
    ∃ (B : FiniteEtale S) (_ : ConnectedSpace B.left) (f : A ⟶ B),
      CategoryTheory.PreGaloisCategory.IsGalois (C := FiniteEtale B.left) (FiniteEtale.mk f.left) ∧
      (∃ ρ : Aut (FiniteEtale.mk f.left), ρ ≠ 1) ∧
      (∀ (τ : Aut (FiniteEtale.mk f.left)) c,
        constantCohomologyPullback τ.asIso.hom.left C 1 c = c) := by
  obtain ⟨B, hB, f, hG, hρ, h⟩ :=
    exists_cyclicIntermediate_preserving_finiteH1Triviality A geom σ hσne
  exact ⟨B, hB, f, hG, hρ, h C hσ⟩

end EtaleFundamentalGroups.Cohomology
