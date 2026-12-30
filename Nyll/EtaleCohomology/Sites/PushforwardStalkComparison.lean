/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.Continuous

/-!
# Natural maps from direct-image stalks to stalks at geometric lifts
-/

@[expose] public section

open Stacks.EtaleCohomology (smallEtaleBaseChange)

noncomputable section

universe u v w

open Stacks.EtaleCohomology (pointSmallEtaleComapFiberIso)
open AlgebraicGeometry CategoryTheory Limits Opposite

namespace EtaleCohomology

variable {X Y : Scheme.{u}} (q : Y ⟶ X)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (t : Spec (CommRingCat.of Ω) ⟶ X)
  (s : {s : Spec (CommRingCat.of Ω) ⟶ Y // s ≫ q = t})

/-- The actual lift into the scheme-theoretic base change of a pointed
étale neighborhood. -/
def etalePushforwardGeometricLift (U : X.Etale)
    (a : (Scheme.pointSmallEtale t).fiber.obj U) :
    (Scheme.pointSmallEtale s.val).fiber.obj ((smallEtaleBaseChange q).obj U) := by
  let f : U.left ⟶ X := U.hom
  let a₀ : Spec (CommRingCat.of Ω) ⟶ U.left := a.left
  have ha : a₀ ≫ f = t := a.w
  have h : a₀ ≫ f = s.val ≫ q := ha.trans s.property.symm
  exact Over.homMk (pullback.lift a₀ s.val h) (pullback.lift_snd _ _ _)

/-- The fibre comparison at a composite point is the scheme-theoretic lift. -/
lemma pointSmallEtaleComapFiberIso_hom_app_lift
    (r : Spec (CommRingCat.of Ω) ⟶ Y)
    (U : X.Etale) (a : (Scheme.pointSmallEtale (r ≫ q)).fiber.obj U) :
    (pointSmallEtaleComapFiberIso q r).hom.app U a =
      etalePushforwardGeometricLift q (r ≫ q) ⟨r, rfl⟩ U a := by
  change ((Over.mapPullbackAdj q).homEquiv (Over.mk r) (Over.mk U.hom)) a = _
  rw [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

/-- The geometric lifts commute with a morphism of ambient neighborhoods. -/
lemma etalePushforwardGeometricLift_naturality {U V : X.Etale} (g : U ⟶ V)
    (a : (Scheme.pointSmallEtale t).fiber.obj U) :
    (Scheme.pointSmallEtale s.val).fiber.map ((smallEtaleBaseChange q).map g)
        (etalePushforwardGeometricLift q t s U a) =
      etalePushforwardGeometricLift q t s V ((Scheme.pointSmallEtale t).fiber.map g a) := by
  obtain ⟨r, hr⟩ := s
  subst t
  have h := (NatTrans.naturality_apply (pointSmallEtaleComapFiberIso q r).hom g a).symm
  rw [pointSmallEtaleComapFiberIso_hom_app_lift,
    pointSmallEtaleComapFiberIso_hom_app_lift] at h
  exact h

variable {A : Type v} [Category.{w} A] [HasColimitsOfSize.{u, u} A]
  (F : Sheaf Y.smallEtaleTopology A)

/-- Restricting a direct-image germ to a chosen geometric lift. -/
def etalePushforwardStalkComponent :
    (Scheme.pointSmallEtale t).sheafFiber.obj
        (((smallEtaleBaseChange q).sheafPushforwardContinuous A
          X.smallEtaleTopology Y.smallEtaleTopology).obj F) ⟶
      (Scheme.pointSmallEtale s.val).sheafFiber.obj F :=
  (Scheme.pointSmallEtale t).presheafFiberDesc
    (fun U a => (Scheme.pointSmallEtale s.val).toPresheafFiber
      ((smallEtaleBaseChange q).obj U) (etalePushforwardGeometricLift q t s U a) F.obj)
    (by
      intro U V g a
      change F.obj.map ((smallEtaleBaseChange q).map g).op ≫
          (Scheme.pointSmallEtale s.val).toPresheafFiber
            ((smallEtaleBaseChange q).obj U) (etalePushforwardGeometricLift q t s U a) F.obj = _
      rw [(Scheme.pointSmallEtale s.val).toPresheafFiber_w,
        etalePushforwardGeometricLift_naturality])

/-- The component comparison sends a representing section to its actual germ
in the pullback neighborhood. -/
lemma toPresheafFiber_etalePushforwardStalkComponent (U : X.Etale)
    (a : (Scheme.pointSmallEtale t).fiber.obj U) :
    (Scheme.pointSmallEtale t).toPresheafFiber U a
        (((smallEtaleBaseChange q).sheafPushforwardContinuous A
          X.smallEtaleTopology Y.smallEtaleTopology).obj F).obj ≫
        etalePushforwardStalkComponent q t s F =
      (Scheme.pointSmallEtale s.val).toPresheafFiber
        ((smallEtaleBaseChange q).obj U) (etalePushforwardGeometricLift q t s U a) F.obj :=
  (Scheme.pointSmallEtale t).toPresheafFiber_presheafFiberDesc _ _ U a

variable {F} {G : Sheaf Y.smallEtaleTopology A}

/-- The component comparison is natural in the actual sheaf. -/
lemma etalePushforwardStalkComponent_naturality (η : F ⟶ G) :
    (Scheme.pointSmallEtale t).sheafFiber.map
        (((smallEtaleBaseChange q).sheafPushforwardContinuous A
          X.smallEtaleTopology Y.smallEtaleTopology).map η) ≫
        etalePushforwardStalkComponent q t s G =
      etalePushforwardStalkComponent q t s F ≫
        (Scheme.pointSmallEtale s.val).sheafFiber.map η := by
  let P : X.Etaleᵒᵖ ⥤ A :=
    (((smallEtaleBaseChange q).sheafPushforwardContinuous A
      X.smallEtaleTopology Y.smallEtaleTopology).obj F).obj
  let Q : X.Etaleᵒᵖ ⥤ A :=
    (((smallEtaleBaseChange q).sheafPushforwardContinuous A
      X.smallEtaleTopology Y.smallEtaleTopology).obj G).obj
  let ηP : P ⟶ Q :=
    (((smallEtaleBaseChange q).sheafPushforwardContinuous A
      X.smallEtaleTopology Y.smallEtaleTopology).map η).hom
  let f : (Scheme.pointSmallEtale t).presheafFiber.obj P ⟶
      (Scheme.pointSmallEtale s.val).presheafFiber.obj F.obj :=
    etalePushforwardStalkComponent q t s F
  let g : (Scheme.pointSmallEtale t).presheafFiber.obj Q ⟶
      (Scheme.pointSmallEtale s.val).presheafFiber.obj G.obj :=
    etalePushforwardStalkComponent q t s G
  change (Scheme.pointSmallEtale t).presheafFiber.map ηP ≫ g =
    f ≫ (Scheme.pointSmallEtale s.val).presheafFiber.map η.hom
  apply (Scheme.pointSmallEtale t).presheafFiber_hom_ext
  intro U a
  have hf : (Scheme.pointSmallEtale t).toPresheafFiber U a P ≫ f =
      (Scheme.pointSmallEtale s.val).toPresheafFiber
        ((smallEtaleBaseChange q).obj U) (etalePushforwardGeometricLift q t s U a) F.obj :=
    toPresheafFiber_etalePushforwardStalkComponent q t s F U a
  have hg : (Scheme.pointSmallEtale t).toPresheafFiber U a Q ≫ g =
      (Scheme.pointSmallEtale s.val).toPresheafFiber
        ((smallEtaleBaseChange q).obj U) (etalePushforwardGeometricLift q t s U a) G.obj :=
    toPresheafFiber_etalePushforwardStalkComponent q t s G U a
  rw [← Category.assoc, (Scheme.pointSmallEtale t).toPresheafFiber_naturality,
    Category.assoc, hg, ← Category.assoc, hf]
  exact ((Scheme.pointSmallEtale s.val).toPresheafFiber_naturality η.hom
    ((smallEtaleBaseChange q).obj U) (etalePushforwardGeometricLift q t s U a)).symm

end EtaleCohomology
