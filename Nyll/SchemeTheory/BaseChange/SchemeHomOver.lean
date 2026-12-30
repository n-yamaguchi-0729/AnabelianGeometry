/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import StacksFrontier.AlgebraicGeometry.Limits.SmallDominantIndex

/-! # Restricting triangles by the inverse image functor

The action on arrows comes from the slice functor. Its cartesian square
gives the projection formula. Identity and composition are functor laws.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace NeronModelInfra

variable {B C X Y Z : Scheme.{u}}

/-- Pull back an arrow of the slice and read off its commuting triangle. -/
def fibreRestrictAlong (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f) :
    SchemeHomOver (pullback.snd g c) (pullback.snd f c) :=
  overHomToSchemeHomOver (g := pullback.snd g c) (f := pullback.snd f c)
    ((Over.pullback c).map (schemeHomOverToOverHom φ))

/-- The arrow after restriction is itself a base change of the original arrow. -/
theorem fibreRestrictAlong_cartesian (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f) :
    IsPullback (fibreRestrictAlong c f g φ).val (pullback.fst g c) (pullback.fst f c) φ.val :=
  (overPullback_map_isPullback c (schemeHomOverToOverHom φ)).flip

@[reassoc (attr := simp)]
theorem fibreRestrictAlong_coe_comp_fst (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f) :
    (fibreRestrictAlong c f g φ).val ≫ pullback.fst f c = pullback.fst g c ≫ φ.val :=
  (fibreRestrictAlong_cartesian c f g φ).w

@[reassoc (attr := simp)]
theorem fibreRestrictAlong_coe_comp_snd (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f) :
    (fibreRestrictAlong c f g φ).val ≫ pullback.snd f c = pullback.snd g c :=
  (fibreRestrictAlong c f g φ).property

theorem fibreRestrictAlong_coe_eq_pullbackMap (c : C ⟶ B) (f : X ⟶ B) (g : Y ⟶ B)
    (φ : SchemeHomOver g f)
    (eq₁ : g ≫ 𝟙 B = φ.val ≫ f) (eq₂ : c ≫ 𝟙 B = 𝟙 C ≫ c) :
    (fibreRestrictAlong c f g φ).val =
      pullback.map g c f c φ.val (𝟙 C) (𝟙 B) eq₁ eq₂ := by
  unfold pullback.map
  apply pullback.hom_ext
  · rw [pullback.lift_fst, fibreRestrictAlong_coe_comp_fst]
  · rw [pullback.lift_snd, Category.comp_id, fibreRestrictAlong_coe_comp_snd]

theorem fibreRestrictAlong_schemeHomOverId (c : C ⟶ B) (f : X ⟶ B) :
    fibreRestrictAlong c f f (schemeHomOverId f) = schemeHomOverId (pullback.snd f c) :=
  congrArg (overHomToSchemeHomOver (g := pullback.snd f c) (f := pullback.snd f c))
    ((Over.pullback c).map_id (Over.mk f))

theorem fibreRestrictAlong_schemeHomOverComp (c : C ⟶ B) (f : X ⟶ B)
    (g : Y ⟶ B) (e : Z ⟶ B) (ψ : SchemeHomOver e g) (φ : SchemeHomOver g f) :
    fibreRestrictAlong c f e (schemeHomOverComp ψ φ) =
      schemeHomOverComp (fibreRestrictAlong c g e ψ) (fibreRestrictAlong c f g φ) :=
  congrArg (overHomToSchemeHomOver (g := pullback.snd e c) (f := pullback.snd f c))
    ((Over.pullback c).map_comp (schemeHomOverToOverHom ψ) (schemeHomOverToOverHom φ))

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]

/-- The base arrow associated to the field-valued algebra. -/
def specGenericFibreInclusion : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

@[simp]
theorem specGenericFibreInclusion_eq :
    specGenericFibreInclusion R K = Spec.map (CommRingCat.ofHom (algebraMap R K)) :=
  rfl

/-- Restrict to the field-valued point. The explicit lift keeps the projection
formulas available when simplifying the definition. -/
def genericFibreRestrict (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) (φ : SchemeHomOver g f) :
    SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K)) :=
  ⟨pullback.lift (pullback.fst g (specGenericFibreInclusion R K) ≫ φ.val)
    (pullback.snd g (specGenericFibreInclusion R K))
    ((Category.assoc _ _ _).trans ((congrArg (pullback.fst g _ ≫ ·) φ.property).trans
      pullback.condition)), (fibreRestrictAlong (specGenericFibreInclusion R K) f g φ).property⟩

theorem fibreRestrictAlong_specGenericFibreInclusion
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (φ : SchemeHomOver g f) :
    fibreRestrictAlong (specGenericFibreInclusion R K) f g φ =
      genericFibreRestrict R K f g φ :=
  rfl

@[simp]
theorem genericFibreRestrict_coe_comp_snd (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) (φ : SchemeHomOver g f) :
    (genericFibreRestrict R K f g φ).val ≫ pullback.snd f (specGenericFibreInclusion R K) =
      pullback.snd g (specGenericFibreInclusion R K) :=
  fibreRestrictAlong_coe_comp_snd _ _ _ φ

@[simp]
theorem genericFibreRestrict_coe_comp_fst (f : X ⟶ Spec (CommRingCat.of R))
    (g : Y ⟶ Spec (CommRingCat.of R)) (φ : SchemeHomOver g f) :
    (genericFibreRestrict R K f g φ).val ≫ pullback.fst f (specGenericFibreInclusion R K) =
      pullback.fst g (specGenericFibreInclusion R K) ≫ φ.val :=
  fibreRestrictAlong_coe_comp_fst _ _ _ φ

theorem genericFibreRestrict_schemeHomOverId (f : X ⟶ Spec (CommRingCat.of R)) :
    genericFibreRestrict R K f f (schemeHomOverId f) =
      schemeHomOverId (pullback.snd f (specGenericFibreInclusion R K)) :=
  fibreRestrictAlong_schemeHomOverId _ _

theorem genericFibreRestrict_schemeHomOverComp
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (e : Z ⟶ Spec (CommRingCat.of R)) (ψ : SchemeHomOver e g) (φ : SchemeHomOver g f) :
    genericFibreRestrict R K f e (schemeHomOverComp ψ φ) =
      schemeHomOverComp (genericFibreRestrict R K g e ψ)
        (genericFibreRestrict R K f g φ) :=
  fibreRestrictAlong_schemeHomOverComp (specGenericFibreInclusion R K) f g e ψ φ

end NeronModelInfra

end
