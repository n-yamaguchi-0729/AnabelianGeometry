/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Powers in the category of schemes over a fixed base -/

@[expose] public noncomputable section

open CategoryTheory NeronModelInfra

namespace AlgebraicGeometry

universe u v w

variable {S C : Scheme.{u}}

/-- A product of copies of one scheme over the base, specified by its
universal property with respect to all test schemes over that base. -/
structure SchemePower (c : C ⟶ S) (I : Type v) where
  /-- The scheme representing the power. -/
  obj : Scheme.{u}
  /-- The morphism to the common base. -/
  base : obj ⟶ S
  /-- The coordinate projections, as morphisms over the base. -/
  proj : I → SchemeHomOver base c
  /-- Every tuple of morphisms over the base admits a unique lift. -/
  isPower : ∀ {T : Scheme.{u}} (t : T ⟶ S),
    Function.Bijective (fun x : SchemeHomOver t base => fun i => schemeHomOverComp x (proj i))

namespace SchemePower

variable {c : C ⟶ S} {I : Type v} (X : SchemePower c I) {T : Scheme.{u}}

/-- Coordinates on the represented functor. -/
def points (t : T ⟶ S) : SchemeHomOver t X.base ≃ (I → SchemeHomOver t c) :=
  Equiv.ofBijective _ (X.isPower t)

theorem points_apply {t : T ⟶ S} (x : SchemeHomOver t X.base) (i : I) :
    X.points t x i = schemeHomOverComp x (X.proj i) := rfl

theorem points_val {t : T ⟶ S} (x : SchemeHomOver t X.base) (i : I) :
    (X.points t x i).val = x.val ≫ (X.proj i).val := rfl

theorem lift_proj {t : T ⟶ S} (x : I → SchemeHomOver t c) (i : I) :
    ((X.points t).symm x).val ≫ (X.proj i).val = (x i).val :=
  congrArg Subtype.val (congrFun ((X.points t).apply_symm_apply x) i)

theorem hom_ext {t : T ⟶ S} {x y : T ⟶ X.obj} (hx : x ≫ X.base = t) (hy : y ≫ X.base = t)
    (h : ∀ i, x ≫ (X.proj i).val = y ≫ (X.proj i).val) : x = y := by
  have he : (⟨x, hx⟩ : SchemeHomOver t X.base) = ⟨y, hy⟩ :=
    (X.points t).injective (funext fun i => Subtype.ext (h i))
  exact congrArg Subtype.val he

/-- Relabelling indices leaves the scheme and its structure map unchanged. -/
def reindex {J : Type w} (e : J ≃ I) : SchemePower c J where
  obj := X.obj
  base := X.base
  proj j := X.proj (e j)
  isPower t := ((X.points t).trans (Equiv.arrowCongr e.symm (Equiv.refl _))).bijective

end SchemePower

end AlgebraicGeometry
