/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Category.FinTopCat

public import Nyll.EtaleFundamentalGroups.GaloisCategories.ConnectedActions
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCover
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
public import Mathlib.CategoryTheory.Galois.Equivalence
import Nyll.EtaleFundamentalGroups.ContinuousActions.FiniteLimitsAndColimits
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FunctorsHomomorphisms.Comparison

/-!
# Actual finite étale covers for arbitrary open subgroups

The quotient action of an arbitrary open subgroup is realized by a connected
object, with no normality assumption and no restriction on the fiber universe.
For a scheme this gives a pointed connected finite étale cover whose fundamental
group is the specified subgroup. The inclusion is the actual homomorphism
induced by the covering morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped FintypeCatDiscrete

namespace CategoryTheory.PreGaloisCategory

universe u₁ u₂ w

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C]

private theorem connected_and_stabilizer_of_action
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (X : C) (Y : Action FintypeCat.{w} (Aut F))
    (e : (functorToAction F).obj X ≅ Y) (y : Y.V)
    [MulAction.IsPretransitive (Aut F) Y.V] :
    IsConnected X ∧ ∃ x : F.obj X,
      MulAction.stabilizer (Aut F) x = MulAction.stabilizer (Aut F) y := by
  let ef : F.obj X ≅ Y.V :=
    (forget₂ (Action FintypeCat (Aut F)) FintypeCat).mapIso e
  have : Nonempty (F.obj X) := ⟨ef.inv y⟩
  have : MulAction.IsPretransitive (Aut F) (F.obj X) :=
    CategoryTheory.pretransitive_of_actionIso e.symm
  refine ⟨FiberFunctor.isConnected_of_isPretransitive F X, ef.inv y, ?_⟩
  ext g
  have he : ef.inv (g • y) = g • ef.inv y :=
    ConcreteCategory.congr_hom (e.inv.comm g) y
  change g • ef.inv y = ef.inv y ↔ g • y = y
  rw [← he]
  exact (ConcreteCategory.bijective_of_isIso ef.inv).injective.eq_iff

/-- Transport transitivity along the specified action isomorphism and use
the inverse image of the identity coset as the distinguished point. -/
theorem connected_and_stabilizer_of_quotient_action
    (F : C ⥤ FintypeCat.{u₁}) [FiberFunctor F]
    (U : OpenSubgroup (Aut F)) (X : C)
    (e : (functorToAction F).obj X ≅ Aut F ⧸ₐ U.toSubgroup) :
    IsConnected X ∧ ∃ x : F.obj X, MulAction.stabilizer (Aut F) x = U.toSubgroup := by
  have : MulAction.IsPretransitive (Aut F) (Aut F ⧸ₐ U.toSubgroup).V :=
    MulAction.isPretransitive_quotient (Aut F) U.toSubgroup
  obtain ⟨hX, x, hx⟩ := connected_and_stabilizer_of_action F X _ e
    (⟦1⟧ : Aut F ⧸ U.toSubgroup)
  exact ⟨hX, x, hx.trans (MulAction.stabilizer_quotient U.toSubgroup)⟩

/-- Every open subgroup is the stabilizer of a point of a connected object,
even when the fiber functor and its source category have different universes. -/
theorem exists_connected_object_point_stabilizer_eq_any_universe
    (F : C ⥤ FintypeCat.{w}) [FiberFunctor F]
    (U : OpenSubgroup (Aut F)) :
    ∃ (X : C) (_ : IsConnected X) (x : F.obj X),
      MulAction.stabilizer (Aut F) x = (U : Subgroup (Aut F)) := by
  obtain ⟨Y, y, htrans, hstab⟩ :=
    ContAction.exists_pretransitive_stabilizer_eq.{max u₁ w, w} U
  let E := functorToContAction F
  let X := E.objPreimage Y
  let e : (functorToAction F).obj X ≅ Y.obj :=
    (ObjectProperty.ι (Action.IsContinuous (V := FintypeCat.{w}) (G := Aut F))).mapIso
      (E.objObjPreimageIso Y)
  obtain ⟨hX, x, hx⟩ := connected_and_stabilizer_of_action F X Y.obj e y
  exact ⟨X, hX, x, hx.trans hstab⟩

end CategoryTheory.PreGaloisCategory

universe u

open CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {S : Scheme.{u}} [ConnectedSpace S]
variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- Every open subgroup is the fundamental group of an actual connected finite
étale cover. The equivalence identifies subgroup inclusion with the actual
homomorphism on fundamental groups induced by the covering map. -/
theorem exists_connectedCover_lift_fundamentalGroup_equiv_openSubgroup
    (xi : Spec (.of Ω) ⟶ S) (U : OpenSubgroup π₁ᵉᵗ(xi)) :
    ∃ (A : FiniteEtale S) (_ : ConnectedSpace A.left)
      (xi' : Spec (.of Ω) ⟶ A.left) (hxi : xi' ≫ A.hom = xi)
      (e : π₁ᵉᵗ(xi') ≃ₜ* U),
      ∀ a : π₁ᵉᵗ(xi'), (e a : π₁ᵉᵗ(xi)) =
        hxi ▸ fundamentalGroupHom A.hom xi' a := by
  obtain ⟨A, hA, x, hx⟩ :=
    exists_connected_object_point_stabilizer_eq_any_universe (fiber xi) U
  have : IsConnected A := hA
  let z : Over.mk xi ⟶ A.toComma := fiberObjEquivHom xi A x
  let xi' : Spec (.of Ω) ⟶ A.left := z.left
  have hxi : xi' ≫ A.hom = xi := z.w
  let H : Subgroup π₁ᵉᵗ(xi) :=
    hxi ▸ MulAction.stabilizer π₁ᵉᵗ(xi' ≫ A.hom)
      (liftedFiberPointOverComposite A xi')
  have hlift : (fiberObjEquivHom xi A).symm (Over.homMk xi' hxi) = x := by
    apply (fiberObjEquivHom xi A).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rfl
  have hH : H = (U : Subgroup π₁ᵉᵗ(xi)) := by
    dsimp only [H]
    rw [transported_stabilizer_liftedFiberPointOverComposite A xi' hxi, hlift, hx]
  let e := fundamentalGroupEquivStabilizerOfLiftOfEq A xi' hxi
  have he (a : π₁ᵉᵗ(xi')) : (e a : π₁ᵉᵗ(xi)) =
      hxi ▸ fundamentalGroupHom A.hom xi' a :=
    fundamentalGroupEquivStabilizerOfLiftOfEq_coe A xi' hxi a
  change (hxi ▸ MulAction.stabilizer π₁ᵉᵗ(xi' ≫ A.hom)
    (liftedFiberPointOverComposite A xi')) = U.toSubgroup at hH
  refine ⟨A, connectedSpace_left_of_isConnected A, xi', hxi, ?_⟩
  change ∃ e' : π₁ᵉᵗ(xi') ≃ₜ* ↥U.toSubgroup,
    ∀ a : π₁ᵉᵗ(xi'), (e' a : π₁ᵉᵗ(xi)) = hxi ▸ fundamentalGroupHom A.hom xi' a
  rw [← hH]
  exact ⟨e, he⟩

/-- An equivalence identifying the original cover-group inclusion with a
subgroup identifies that subgroup with the actual lifted-point stabilizer. -/
theorem liftedFiberPoint_stabilizer_eq_of_groupEquiv
    (xi : Spec (.of Ω) ⟶ S) (A : FiniteEtale S)
    (x : Spec (.of Ω) ⟶ A.left) (hx : x ≫ A.hom = xi)
    (N : Subgroup π₁ᵉᵗ(xi)) (e : π₁ᵉᵗ(x) ≃ₜ* N)
    (he : ∀ g : π₁ᵉᵗ(x), (e g : π₁ᵉᵗ(xi)) = hx ▸ fundamentalGroupHom A.hom x g) :
    MulAction.stabilizer π₁ᵉᵗ(xi)
      ((fiberObjEquivHom xi A).symm (Over.homMk x hx)) = N := by
  subst xi
  change MulAction.stabilizer π₁ᵉᵗ(x ≫ A.hom) (liftedFiberPoint A x) = N
  let s := fundamentalGroupEquivStabilizerOfLift A x
  have hs (g : π₁ᵉᵗ(x)) : (s g : π₁ᵉᵗ(x ≫ A.hom)) =
      fundamentalGroupHom A.hom x g := fundamentalGroupEquivStabilizerOfLift_coe A x g
  apply Subgroup.ext
  intro g
  constructor
  · intro hg
    let z := s.symm ⟨g, hg⟩
    have hz : (e z : π₁ᵉᵗ(x ≫ A.hom)) = g :=
      (he z).trans ((hs z).symm.trans
        (congrArg Subtype.val (s.apply_symm_apply ⟨g, hg⟩)))
    exact hz ▸ (e z).property
  · intro hg
    let z := e.symm ⟨g, hg⟩
    have hz : (s z : π₁ᵉᵗ(x ≫ A.hom)) = g :=
      (hs z).trans ((he z).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)))
    exact hz ▸ (s z).property

end AlgebraicGeometry.FiniteEtale
