/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TopologicalInvarianceFundamental.UniversalHomeomorphismEquivalence
import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral

/-!
# Universal homeomorphisms preserve finite étale covers

Tag 04DF identifies the three morphism conditions with a universal homeomorphism.
Tag 0BQN then gives the Stacks base-change equivalence. Changing the finite
étale predicate on each end gives the pullback used by the geometric fiber
functor and hence its actual continuous fundamental-group homomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.FiniteEtale

/-- Pullback along a universal homeomorphism is an equivalence on finite
étale covers, with no finiteness assumptions on the schemes. -/
@[stacks 0BQN]
theorem pullback_isEquivalence_of_universalHomeomorphism
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f] :
    (FiniteEtale.pullback f).IsEquivalence := by
  have : UniversalHomeomorphism f :=
    (universalHomeomorphism_iff_integral_universallyInjective_surjective f).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  have : (finiteEtaleBaseChange f).IsEquivalence :=
    finiteEtaleBaseChange_isEquivalence_of_universalHomeomorphism f
  change ((equivStacks Y).functor ⋙ finiteEtaleBaseChange f ⋙ (equivStacks X).inverse).IsEquivalence
  infer_instance

/-- For connected schemes, the actual induced homomorphism of fundamental
groups along a universal homeomorphism is a topological group isomorphism. -/
theorem universalHomeomorphism_fundamentalGroup_invariance
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y] (f : X ⟶ Y)
    [IsIntegralHom f] [UniversallyInjective f] [Surjective f]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ X) :
    ∃ e : π₁ᵉᵗ(ξ) ≃ₜ* π₁ᵉᵗ(ξ ≫ f),
      ∀ a : π₁ᵉᵗ(ξ), e a = fundamentalGroupHom f ξ a := by
  let : (FiniteEtale.pullback f).IsEquivalence :=
    pullback_isEquivalence_of_universalHomeomorphism f
  exact ⟨fundamentalGroupEquivOfPullbackEquivalence f ξ,
    fundamentalGroupEquivOfPullbackEquivalence_apply f ξ⟩

end AlgebraicGeometry.FiniteEtale
