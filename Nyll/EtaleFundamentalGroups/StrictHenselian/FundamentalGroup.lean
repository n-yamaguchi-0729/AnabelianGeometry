/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.HenselianResidueFundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldFunctoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkHenselian
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkResidue
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategory.InertiaDiagram
import Nyll.EtaleFundamentalGroups.FiniteEtale.TrivialBaseChangeAlgebra
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.NormalLocalExactSequence

/-!
# The fundamental group of an actual strictly Henselian spectrum

Over a strictly henselian local ring every finite étale cover is a finite
coproduct of terminal objects. The action on each geometric fiber is
therefore trivial, including at points over the fraction field.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- Every geometric fundamental group of a strictly Henselian local ring is
trivial. No finiteness or Noetherian hypothesis on the ring is needed. -/
theorem subsingleton_fundamentalGroup_of_strictHenselian
    (R : Type u) [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of R)) : Subsingleton π₁ᵉᵗ(s) := by
  have : ConnectedSpace (Spec (.of R)) := connectedSpace_spec_of_isLocalRing R
  refine ⟨fun g h => ?_⟩
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext W
  apply FintypeCat.hom_ext
  intro w
  have fixed := (isFiniteCoproductOfTerminal_equivStacks_iff_fixed s W).mp
    (isFiniteCoproductOfTerminal_of_henselian_isSepClosed R
      ((equivStacks (Spec
      (.of R))).functor.obj W))
  exact (fixed g w).trans (fixed h w).symm

/-- The actual geometric etale stalk has trivial fundamental group at every
geometric point of its spectrum. -/
theorem subsingleton_fundamentalGroup_geometricStalk
    {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X)
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (t : Spec (.of Ω') ⟶ Spec (geometricStalk s)) : Subsingleton π₁ᵉᵗ(t) := by
  exact @subsingleton_fundamentalGroup_of_strictHenselian
    (geometricStalk s) inferInstance (geometricStalk_henselianLocalRing s)
    (geometricStalk_residueField_isSepClosed s) Ω' inferInstance inferInstance t

end EtaleFundamentalGroups.StrictHenselian
