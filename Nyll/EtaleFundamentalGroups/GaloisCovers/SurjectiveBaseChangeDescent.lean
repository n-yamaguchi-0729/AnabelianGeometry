/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Nyll.EtaleFundamentalGroups.GaloisCovers.Basic
public import Nyll.SchemeTheory.FiniteEtale.DensePullback
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Galois.GaloisObjects
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.Basic
import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality

/-!
# Detecting Galois descent by the actual deck-transformation map

Suppose a finite étale cover becomes Galois after surjective base change
between connected schemes. It is Galois before base change exactly when
every deck transformation after base change descends through the actual
pullback functor.

Surjectivity on source schemes descends connectedness of the cover.
Faithfulness of dominant pullback makes its map on automorphism groups
injective. The geometric fibre comparison identifies the two fibres,
so the deck group of the Galois pullback has cardinality equal to the
size of the original fibre.

This is used after finite coefficient descent of the finitely many
automorphisms of a geometric Galois cover. It does not assume that those
automorphisms have descended or assert a finite-field model without
constructing one.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory

namespace EtaleFundamentalGroups

universe u

/-- The Stacks faithfulness theorem for dominant pullback detects equality
of the actual deck transformations. -/
theorem mapAut_injective_of_dominant_pullback
    {S T : Scheme.{u}} (j : T ⟶ S) [IsDominant j] (Y : FiniteEtale S) :
    Function.Injective ((FiniteEtale.pullback j).mapAut Y) := by
  let F := FiniteEtale.pullback j
  have : F.Faithful := FiniteEtale.pullback_faithful_of_isDominant j
  intro σ τ h
  apply Aut.ext
  apply Iso.ext
  apply F.map_injective
  exact congrArg (fun a : Aut (F.obj Y) => a.asIso.hom) h

/-- For a connected cover whose dominant pullback is Galois, descent of
deck transformations can be tested at any one geometric point. -/
theorem isGalois_iff_surjective_mapAut_of_dominant_pullback
    {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
    (j : T ⟶ S) [IsDominant j] (Y : FiniteEtale S) [IsConnected Y]
    [IsGalois ((FiniteEtale.pullback j).obj Y)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ξ : Spec (.of Ω) ⟶ T) :
    IsGalois Y ↔ Function.Surjective ((FiniteEtale.pullback j).mapAut Y) := by
  let F := FiniteEtale.pullback j
  let P := F.obj Y
  have inj := mapAut_injective_of_dominant_pullback j Y
  have degree : Nat.card (Aut P) = Nat.card ((FiniteEtale.fiber (ξ ≫ j)).obj Y) := by
    have card := (isGalois_iff_card_aut_eq_card_fiber (FiniteEtale.fiber ξ) P).mp inferInstance
    exact card.trans (Nat.card_congr (FintypeCat.equivEquivIso.symm
      ((FiniteEtale.pullbackFiberIso j ξ).app Y)))
  rw [isGalois_iff_card_aut_eq_card_fiber (FiniteEtale.fiber (ξ ≫ j)) Y, ← degree]
  constructor
  · intro h
    exact ((Nat.bijective_iff_injective_and_card (F.mapAut Y)).mpr ⟨inj, h⟩).surjective
  · intro h
    exact Nat.card_congr (Equiv.ofBijective (F.mapAut Y) ⟨inj, h⟩)

/-- If a cover becomes Galois after surjective base change, being Galois
before base change is equivalent to surjectivity of the actual pullback
map on deck-transformation groups. Connectedness before base change is
proved from the original surjection. -/
theorem isGalois_iff_surjective_mapAut_of_surjective_baseChange
    {S T : Scheme.{u}} [ConnectedSpace S] [ConnectedSpace T]
    (j : T ⟶ S) [Surjective j] (Y : FiniteEtale S) :
    let F := FiniteEtale.pullback j
    let P := F.obj Y
    ∀ [IsGalois P], IsGalois Y ↔ Function.Surjective (F.mapAut Y) := by
  intro F P hGaloisP
  have : ConnectedSpace P.left := FiniteEtale.connectedSpace_left_of_isConnected P
  let y : Y.left ⟶ S := Y.hom
  have : IsFiniteEtale y := Y.prop
  let p : P.left ⟶ Y.left := pullback.fst y j
  have : Surjective p := inferInstanceAs (Surjective (pullback.fst y j))
  have : ConnectedSpace Y.left := p.surjective.connectedSpace p.continuous
  have : IsConnected Y := FiniteEtale.isConnected_of_connectedSpace_left Y
  let t : T := Classical.choice (inferInstance : Nonempty T)
  let Ω := AlgebraicClosure (T.residueField t)
  let ξ : Spec (.of Ω) ⟶ T :=
    Spec.map (CommRingCat.ofHom (algebraMap (T.residueField t) Ω)) ≫
      T.fromSpecResidueField t
  exact isGalois_iff_surjective_mapAut_of_dominant_pullback j Y ξ

end EtaleFundamentalGroups
