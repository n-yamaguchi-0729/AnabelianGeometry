/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
public import Nyll.EtaleCohomology.Sites.SetSheafFunctors
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.Basic
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Over
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.UnderivedExtensionByZeroPasting
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.QuasiCoherentSheaves.CohomologyAtAnObjectCollapse

/-!
# Restriction along an étale morphism

Composition with an étale morphism defines a continuous functor of small
étale sites. Its adjunction with scheme base change identifies actual inverse
image of set-valued sheaves with restriction of their underlying presheaves.
This makes local representers on an étale trivializing cover available for
effective descent, with their ordinary functorial sections.
-/

@[expose] public section

open Stacks.EtaleCohomology (smallEtaleBaseChange)
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

noncomputable section

universe u v w

open AlgebraicGeometry.Scheme.Etale (smallEtaleComposeBaseChangeAdj)
open AlgebraicGeometry CategoryTheory Limits

namespace EtaleCohomology

variable {U X : Scheme.{u}} (f : U ⟶ X) [hf : Etale f]

variable (A : Type v) [Category.{w} A]

/-- Restriction of sheaves by precomposition with the étale postcomposition functor. -/
def etaleRestriction : Sheaf X.smallEtaleTopology A ⥤ Sheaf U.smallEtaleTopology A :=
  (smallEtaleCompose f).sheafPushforwardContinuous A
    U.smallEtaleTopology X.smallEtaleTopology

/-- Restriction along an étale morphism is left adjoint to direct image. -/
def etaleRestrictionPushforwardAdjunction :
    etaleRestriction f A ⊣ (smallEtaleBaseChange f).sheafPushforwardContinuous A
      X.smallEtaleTopology U.smallEtaleTopology :=
  (smallEtaleComposeBaseChangeAdj f).sheafPushforwardContinuous
    U.smallEtaleTopology X.smallEtaleTopology

/-- The constructed inverse image is naturally isomorphic to ordinary restriction. -/
def etaleSetPullbackRestrictionIso : etaleSetPullback f ≅ etaleRestriction f (Type u) :=
  (etaleSetPullbackPushforwardAdjunction f).leftAdjointUniq
    (etaleRestrictionPushforwardAdjunction f (Type u))

end EtaleCohomology

namespace EtaleCohomology

section CartesianRestriction

open Stacks.EtaleCohomology.ExtensionByZeroPasting
  (smallEtaleComposeBaseChangeIsoOfIsPullback_inv_app_left_fst)

variable {X Y U : Scheme.{u}} (i : U ⟶ X) [Etale i] (f : Y ⟶ X)

/-- Pullback pasting on the small étale sites. We keep the components as
`isoPullback.hom` so that the section formulas for units and representables
compute by definition. Their naturality follows from the Stacks comparison. -/
def etaleRestrictionBaseChangeSiteIsoOfIsPullback
    {P : Scheme.{u}} (p : P ⟶ U) (g : P ⟶ Y) [Etale g]
    (H : IsPullback p g i f) :
    smallEtaleBaseChange p ⋙ smallEtaleCompose g ≅
      smallEtaleCompose i ⋙ smallEtaleBaseChange f := by
  let e (V : U.Etale) :
      (smallEtaleCompose g).obj ((smallEtaleBaseChange p).obj V) ≅
        (smallEtaleBaseChange f).obj ((smallEtaleCompose i).obj V) :=
    MorphismProperty.Over.isoMk
      (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤)
      ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback
      ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback_hom_snd
  refine NatIso.ofComponents e ?_
  let c := Scheme.Etale.smallEtaleComposeBaseChangeIsoOfIsPullback H
  have he (V : U.Etale) : (e V).hom = c.inv.app V := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext (f := V.hom ≫ i) (g := f)
    · exact ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback_hom_fst.trans
        (smallEtaleComposeBaseChangeIsoOfIsPullback_inv_app_left_fst H V).symm
    · exact (e V).hom.w.trans (c.inv.app V).w.symm
  intro V W a
  rw [he V, he W]
  exact c.inv.naturality a

variable (A : Type v) [Category.{w} A]

/-- Actual direct image commutes with restriction to an étale base change.
No properness or finiteness hypothesis is imposed on the original morphism. -/
def etaleRestrictionPushforwardBaseChangeIsoOfIsPullback
    {P : Scheme.{u}} (p : P ⟶ U) (g : P ⟶ Y) [Etale g]
    (H : IsPullback p g i f) :
    (smallEtaleBaseChange f).sheafPushforwardContinuous A
        X.smallEtaleTopology Y.smallEtaleTopology ⋙ etaleRestriction i A ≅
      etaleRestriction g A ⋙
        (smallEtaleBaseChange p).sheafPushforwardContinuous A
          U.smallEtaleTopology P.smallEtaleTopology := by
  let : (smallEtaleBaseChange p ⋙ smallEtaleCompose g).IsContinuous
      U.smallEtaleTopology Y.smallEtaleTopology :=
    Functor.isContinuous_comp (smallEtaleBaseChange p) (smallEtaleCompose g)
      U.smallEtaleTopology P.smallEtaleTopology Y.smallEtaleTopology
  exact Functor.sheafPushforwardContinuousComp'
      (etaleRestrictionBaseChangeSiteIsoOfIsPullback i f p g H).symm A
      U.smallEtaleTopology X.smallEtaleTopology Y.smallEtaleTopology ≪≫
    (Functor.sheafPushforwardContinuousComp
      (smallEtaleBaseChange p) (smallEtaleCompose g)
      A U.smallEtaleTopology P.smallEtaleTopology
      Y.smallEtaleTopology).symm

end CartesianRestriction

end EtaleCohomology
