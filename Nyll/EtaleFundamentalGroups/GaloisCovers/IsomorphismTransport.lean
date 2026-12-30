/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GaloisCovers.Basic
public import Nyll.SchemeTheory.FiniteEtale.DensePullback
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.SetTheory.Cardinal.Finite
import StacksFrontier.CategoryTheory.Galois.ObjectEquivalence

/-!
# Galois covers under actual isomorphisms

An isomorphism of finite étale covers preserves the Galois property.
An isomorphism of base schemes also preserves it under the actual
pullback functor, together with the automorphism-group order.

For a base isomorphism, the pullback functor is an equivalence. The Stacks
transport theorem supplies the Galois property, and full faithfulness
identifies the two automorphism groups.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The categorical Galois property is transported along an actual
isomorphism of finite étale covers. -/
theorem isGalois_of_iso {S : Scheme.{u}} [ConnectedSpace S]
    {Y Z : FiniteEtale S} (e : Y ≅ Z) [IsGalois Y] : IsGalois Z := by
  let G : FiniteEtale S ⥤ Scheme.{u} := forget S ⋙ Over.forget S
  have : ConnectedSpace Y.left := connectedSpace_left_of_isConnected Y
  have : ConnectedSpace Z.left := (G.mapIso e).hom.homeomorph.connectedSpace_iff.mp
    (inferInstance : ConnectedSpace Y.left)
  have : IsConnected Z := isConnected_of_connectedSpace_left Z
  let F := CategoryTheory.GaloisCategory.getFiberFunctor (FiniteEtale S)
  have hAut : Nat.card (Aut Z) = Nat.card (Aut Y) :=
    Nat.card_congr (Aut.autMulEquivOfIso e).symm.toEquiv
  have hFiber : Nat.card (F.obj Y) = Nat.card (F.obj Z) :=
    Nat.card_congr (FintypeCat.equivEquivIso.symm (F.mapIso e))
  exact (PreGaloisCategory.isGalois_iff_card_aut_eq_card_fiber F Z).mpr
    (hAut.trans (((PreGaloisCategory.isGalois_iff_card_aut_eq_card_fiber F Y).mp
      inferInstance).trans hFiber))

/-- Pullback along a base isomorphism preserves the Galois property and
the exact automorphism-group order. -/
theorem isGalois_pullback_and_card_aut_of_isIso
    {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
    (j : S ⟶ T) [IsIso j] (Y : FiniteEtale T) [IsGalois Y] :
    let P := (pullback j).obj Y
    IsGalois P ∧ Nat.card (Aut P) = Nat.card (Aut Y) := by
  intro P
  have : (finiteEtaleBaseChange j).IsEquivalence :=
    isEquivalence_finiteEtaleBaseChange_of_isIso j
  have : (pullback j).IsEquivalence := by unfold pullback; infer_instance
  let ff := Functor.FullyFaithful.ofFullyFaithful (pullback j)
  exact ⟨isGalois_obj_of_isEquivalence (pullback j) Y,
    Nat.card_congr (ff.autMulEquivOfFullyFaithful Y).symm.toEquiv⟩

end AlgebraicGeometry.FiniteEtale
