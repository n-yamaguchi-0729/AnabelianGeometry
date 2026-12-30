/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Surjectivity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality

/-!
# Fundamental groups and nonempty open immersions

For a normal locally Noetherian integral scheme, restriction to a nonempty
open subscheme induces a surjection on etale fundamental groups.  The proof
uses the connected-object criterion for surjectivity: a connected finite-etale
cover has integral source, so its pullback to a nonempty open remains
connected.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- If base change along a morphism of connected schemes preserves connected
finite-etale covers, then that base-change functor is fully faithful.

This is the connected-object form of the Galois-category surjectivity
criterion, applied to the actual geometric fiber comparison. -/
theorem pullback_fullyFaithful_of_preserves_connected
    {X U : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace U]
    (j : U ⟶ X)
    (hconnected : ∀ W : FiniteEtale X, IsConnected W →
      IsConnected ((pullback j).obj W)) :
    Nonempty (pullback j).FullyFaithful := by
  let xi := U.algClosedPointHom (Classical.arbitrary U)
  exact ((autHomOfCompIso_surjective_tfae
    (fiber (xi ≫ j)) (fiber xi) (pullback j)
    (pullbackFiberIso j xi)).out 3 2).mp hconnected

/-- A nonempty open immersion into a normal locally Noetherian integral
scheme induces a surjection on etale fundamental groups. -/
theorem fundamentalGroupHom_surjective_of_isOpenImmersion
    {X U : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] [Nonempty U]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ U) :
    Function.Surjective (fundamentalGroupHom j ξ) := by
  let : IsIntegral U := isIntegral_of_isOpenImmersion j
  let : ConnectedSpace X := inferInstance
  let : ConnectedSpace U := inferInstance
  change Function.Surjective
    (autHomOfCompIso (pullback j) (pullbackFiberIso j ξ))
  apply ((autHomOfCompIso_surjective_tfae
    (fiber (ξ ≫ j)) (fiber ξ) (pullback j)
    (pullbackFiberIso j ξ)).out 3 1).mp
  intro Y hY
  let : IsConnected Y := hY
  exact EtaleFundamentalGroups.pullback_obj_isConnected_of_isOpenImmersion
    j Y

end AlgebraicGeometry.FiniteEtale
