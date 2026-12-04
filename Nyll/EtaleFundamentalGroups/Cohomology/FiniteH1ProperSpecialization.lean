/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Cohomology.FiniteH1Comparison
public import Nyll.EtaleFundamentalGroups.Cohomology.H1CharacterPullback

/-! # Lifting the proper finite cohomology correction across specialization -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups.Cohomology

variable {A : AddCommGrpCat.{u}} [Finite A]

/-- A pullback inducing the original topological fundamental-group equivalence
is surjective on the actual finite-coefficient H¹. -/
theorem constantFiniteH1Pullback_surjective_of_fundamentalGroupEquiv
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (basePoint : Spec (.of Ω) ⟶ X)
    (e : Aut (FiniteEtale.fiber basePoint) ≃ₜ* Aut (FiniteEtale.fiber (basePoint ≫ f)))
    (he : ∀ g, e g = FiniteEtale.fundamentalGroupHom f basePoint g) :
    Function.Surjective (constantCohomologyPullback f A 1) := by
  let : TopologicalSpace (Multiplicative A) := ⊥
  intro a
  let χ := h1Character A basePoint a
  let χ₀ := χ.comp (ContinuousMonoidHom.toContinuousMonoidHom e.symm)
  obtain ⟨a₀, ha₀⟩ := h1Character_surjective A (basePoint ≫ f) χ₀
  refine ⟨a₀, h1Character_injective A basePoint ?_⟩
  rw [← h1Character_schemePullback f A basePoint a₀, ha₀]
  apply ContinuousMonoidHom.ext
  intro σ
  change χ (e.symm (FiniteEtale.fundamentalGroupHom f basePoint σ)) = χ σ
  rw [← he σ, e.symm_apply_apply]

end EtaleFundamentalGroups.Cohomology
