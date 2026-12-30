/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.GaloisCategory
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleConnectedObjects
import StacksFrontier.CategoryTheory.Galois.ObjectEquivalence

/-!
# Connected finite étale covers

The equivalence with the Stacks category retains the underlying schemes.
It transfers the Stacks comparison between categorical connectedness and
connectedness of the source scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Pulling a nonempty finite etale cover of a preconnected base back to a
nonempty scheme again has nonempty source. -/
theorem pullback_obj_nonempty {S T : Scheme.{u}} [PreconnectedSpace T]
    (f : S ⟶ T) [Nonempty S] (Y : FiniteEtale T) [Nonempty Y.left] :
    Nonempty ((pullback f).obj Y).left := by
  let : IsFiniteEtale Y.hom := Y.prop
  let : PreconnectedSpace ↑((Functor.fromPUnit T).obj Y.right) := by
    change PreconnectedSpace T
    infer_instance
  let : Nonempty ((Functor.id Scheme).obj Y.left) := by
    change Nonempty Y.left
    infer_instance
  let : Surjective Y.hom := IsFiniteEtale.surjective Y.hom
  obtain ⟨s⟩ := (inferInstance : Nonempty S)
  obtain ⟨y, hy⟩ := Y.hom.surjective (f.base s)
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback y s hy
  exact ⟨z⟩

/-- A finite étale cover with nonempty source is not initial. -/
theorem notInitial_of_nonempty_left {X : Scheme.{u}} [ConnectedSpace X]
    (Y : FiniteEtale X) [Nonempty Y.left] : IsInitial Y → False := by
  intro h
  let G := (equivStacks X).functor
  have hG : IsInitial (G.obj Y) := IsInitial.isInitialObj G Y h
  exact (AlgebraicGeometry.isEmpty_left_of_isInitial_finiteEtaleOver (G.obj Y) hG).elim
    (Classical.arbitrary Y.left)

/-- A finite étale cover that is not initial has a nonempty source scheme. -/
theorem nonempty_left_of_notInitial {X : Scheme.{u}} [ConnectedSpace X]
    (Y : FiniteEtale X) (hY : IsInitial Y → False) : Nonempty Y.left := by
  apply not_isEmpty_iff.mp
  intro hEmpty
  let G := (equivStacks X).functor
  have : IsEmpty (G.obj Y).left := hEmpty
  exact hY (IsInitial.isInitialOfObj G Y
    (AlgebraicGeometry.isInitial_finiteEtaleOver_of_isEmpty_left (G.obj Y)))

/-- A categorically connected finite étale cover has connected source scheme. -/
theorem connectedSpace_left_of_isConnected {X : Scheme.{u}} [ConnectedSpace X]
    (Y : FiniteEtale X) [IsConnected Y] : ConnectedSpace Y.left :=
  AlgebraicGeometry.connectedSpace_left_of_isConnected ((equivStacks X).functor.obj Y)
    (isConnected_obj_of_isEquivalence (equivStacks X).functor Y)

/-- A finite étale cover with connected source scheme is categorically connected. -/
theorem isConnected_of_connectedSpace_left {X : Scheme.{u}} [ConnectedSpace X]
    (Y : FiniteEtale X) [ConnectedSpace Y.left] : IsConnected Y := by
  let E := equivStacks X
  have : ConnectedSpace (E.functor.obj Y).left := inferInstanceAs (ConnectedSpace Y.left)
  have : IsConnected (E.functor.obj Y) := AlgebraicGeometry.isConnected_of_connectedSpace_left _
  change IsConnected (E.inverse.obj (E.functor.obj Y))
  exact isConnected_obj_of_isEquivalence E.inverse (E.functor.obj Y)

end AlgebraicGeometry.FiniteEtale
