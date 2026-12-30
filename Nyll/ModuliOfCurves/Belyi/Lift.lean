/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.EquivariantFiberCoverIso

/-!
# From a trivial action on the fundamental group to compatible lifts

The isomorphism of fiber functors specifies all the maps of finite sets.
Full faithfulness realizes these same maps on the covers, so naturality
survives the passage from fibers to schemes.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

universe u v w

section

variable {C : Type u} [Category.{v} C] {P : C ⥤ C} {F : C ⥤ FintypeCat.{w}}
  (e : P ⋙ F ≅ F) (he : ∀ a : Aut F, autHomOfCompIso P e a = a)

include he

private theorem equivariant_inv (U : C) (a : Aut F) (x : F.obj U) :
    e.inv.app U (a • x) = a • (show F.obj (P.obj U) from e.inv.app U x) := by
  have h := congrArg (fun b : Aut F => b.asIso.hom.app U x) (he a)
  change (e.app U).hom (a.asIso.hom.app (P.obj U) ((e.app U).inv x)) =
    a.asIso.hom.app U x at h
  change (e.app U).inv (a.asIso.hom.app U x) =
    a.asIso.hom.app (P.obj U) ((e.app U).inv x)
  rw [← h, FintypeCat.hom_inv_id_apply]

variable [GaloisCategory C] [FiberFunctor F]

/-- The comparison over the identity on the fundamental group lifts naturally. -/
theorem exists_lift : Nonempty (𝟭 C ⟶ P) := by
  let i (U : C) : F.obj U ≃ F.obj (P.obj U) :=
    FintypeCat.equivEquivIso.symm (e.app U).symm
  let j (U : C) : U ≅ P.obj U :=
    coverIsoOfEquivariantFiberEquiv F (i U) (equivariant_inv e he U)
  have hj (U : C) : F.map (j U).hom = e.inv.app U :=
    FintypeCat.hom_ext _ _ (coverIsoOfEquivariantFiberEquiv_hom_apply F (i U)
      (equivariant_inv e he U))
  refine ⟨⟨fun U => (j U).hom, ?_⟩⟩
  intro U V f
  apply F.map_injective
  change F.map (f ≫ (j V).hom) = F.map ((j U).hom ≫ P.map f)
  rw [Functor.map_comp, Functor.map_comp, hj V, hj U]
  exact e.inv.naturality f

end

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- Compatible lifts through every arrow in the category of finite étale covers. -/
def HasNaturalLifts (θ : Y ⟶ Y) : Prop :=
  ∃ Φ : ∀ U : FiniteEtale Y, U.left ⟶ U.left,
    (∀ U, Φ U ≫ U.hom = U.hom ≫ θ) ∧
    ∀ (U V : FiniteEtale Y) (i : U ⟶ V), Φ U ≫ i.left = i.left ≫ Φ V

theorem natural_lifts_of_transformation (θ : Y ⟶ Y)
    (j : 𝟭 (FiniteEtale Y) ⟶ pullback θ) : HasNaturalLifts θ := by
  refine ⟨fun U => (j.app U).left ≫ Limits.pullback.fst U.hom θ, ?_, ?_⟩
  · intro U
    have hs : (j.app U).left ≫ Limits.pullback.snd U.hom θ = U.hom :=
      MorphismProperty.Over.w (j.app U)
    erw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hs]
  · intro U V i
    have hf : ((pullback θ).map i).left ≫ Limits.pullback.fst V.hom θ =
        Limits.pullback.fst U.hom θ ≫ i.left :=
      finiteEtaleBaseChange_map_left_fst θ ((equivStacks Y).functor.map i)
    have he : i.left ≫ (j.app V).left = (j.app U).left ≫ ((pullback θ).map i).left :=
      congrArg (fun b : U ⟶ (pullback θ).obj V => b.left) (j.naturality i)
    erw [Category.assoc, ← hf, ← Category.assoc, ← he, Category.assoc]

/-- If θ induces the identity up to change of base point, then θ lifts
compatibly to all finite étale covers. -/
theorem natural_lifts_of_trivial [ConnectedSpace Y] [IsSepClosed Ω]
    (θ : Y ⟶ Y) (x : Spec (.of Ω) ⟶ Y) (t : fiber (x ≫ θ) ≅ fiber x)
    (ht : ∀ a : Aut (fiber x), t.conjAut (fundamentalGroupHom θ x a) = a) :
    HasNaturalLifts θ := by
  let e := pullbackFiberIso θ x ≪≫ t
  have he (a : Aut (fiber x)) : autHomOfCompIso (pullback θ) e a = a := by
    rw [autHomOfCompIso_apply, Iso.trans_conjAut]
    exact ht a
  obtain ⟨j⟩ := exists_lift e he
  exact natural_lifts_of_transformation θ j

end Nyll.ModuliOfCurves.Belyi
