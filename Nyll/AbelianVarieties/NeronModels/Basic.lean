/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver

/-!
# Coordinates and the Néron property

A point of a product over the base is determined by two triangles with a common
source. This also applies to the graph, where the left triangle lands in a product.
The mapping property tests the action of base change on morphisms into the model.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace NeronModelInfra

/-- Assemble two relative points into an ordinary map to the fibre product. -/
abbrev pairOverBase {B T X Y : Scheme.{u}} {t : T ⟶ B} {f : X ⟶ B} {g : Y ⟶ B}
    (a : SchemeHomOver t f) (b : SchemeHomOver t g) : T ⟶ pullback f g :=
  pullback.lift a.val b.val (a.property.trans b.property.symm)

section PartialMultiplication

variable {S Y : Scheme.{u}} (y : Y ⟶ S)
variable (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

/-- On the domain of the law, send (a,b) to (a,ab). -/
abbrev firstMultiplicationChart : (U : Scheme.{u}) ⟶ pullback y y :=
  pairOverBase (f := y) ⟨U.ι ≫ pullback.fst y y, Category.assoc _ _ _⟩ m

/-- On the domain of the law, send (a,b) to (ab,b). -/
abbrev secondMultiplicationChart : (U : Scheme.{u}) ⟶ pullback y y :=
  pairOverBase (g := y) m ⟨U.ι ≫ pullback.snd y y, by
    rw [Category.assoc, pullback.condition (f := y) (g := y)]⟩

/-- Parenthesize the three inputs as ((a,b),c). -/
abbrev tripleFiberProduct : Scheme.{u} :=
  pullback (pullback.fst y y ≫ y) y

/-- Record both the input pair and the value of the law. -/
abbrev multiplicationGraph : (U : Scheme.{u}) ⟶ tripleFiberProduct y :=
  pairOverBase (f := pullback.fst y y ≫ y) ⟨U.ι, rfl⟩ m

/-- Forget c. -/
abbrev firstSecondProjection : tripleFiberProduct y ⟶ pullback y y :=
  pullback.fst (pullback.fst y y ≫ y) y

/-- Pair a chosen coordinate of (a,b) with c. -/
abbrev coordinateWithThird (p : SchemeHomOver (pullback.fst y y ≫ y) y) :
    tripleFiberProduct y ⟶ pullback y y :=
  pairOverBase (f := y) (g := y) (t := firstSecondProjection y ≫ pullback.fst y y ≫ y)
    ⟨firstSecondProjection y ≫ p.val, by rw [Category.assoc, p.property]⟩
    ⟨pullback.snd (pullback.fst y y ≫ y) y, pullback.condition.symm⟩

/-- Forget b. -/
abbrev firstThirdProjection : tripleFiberProduct y ⟶ pullback y y :=
  coordinateWithThird y ⟨pullback.fst y y, rfl⟩

/-- Forget a. -/
abbrev secondThirdProjection : tripleFiberProduct y ⟶ pullback y y :=
  coordinateWithThird y ⟨pullback.snd y y, pullback.condition.symm⟩

end PartialMultiplication

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]
variable {X Y : Scheme.{u}}

/-- Base change to the given field induces bijections on maps out of smooth objects. -/
def NeronUniqueExtension (f : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of R)), Smooth t →
    Function.Bijective (fibreRestrictAlong (specGenericFibreInclusion R K) f t)

/-- A separated smooth model of finite type satisfying the Néron property. -/
structure NeronModelPropertyBundle [IsDedekindDomain R] [IsFractionRing R K]
    (f : X ⟶ Spec (CommRingCat.of R)) : Prop where
  /-- The model is smooth. -/
  smooth : Smooth f
  /-- The model is separated. -/
  separated : IsSeparated f
  /-- The model is locally of finite type. -/
  locallyOfFiniteType : LocallyOfFiniteType f
  /-- The model is quasi-compact. -/
  quasiCompact : QuasiCompact f
  /-- The model satisfies the unique extension property. -/
  neronMapping : NeronUniqueExtension R K f

section Extension

variable {R K}
variable [IsDedekindDomain R] [IsFractionRing R K]
variable {f : X ⟶ Spec (CommRingCat.of R)}

/-- A generic-fibre morphism from a smooth test scheme has a unique extension. -/
theorem NeronModelPropertyBundle.existsUnique_extension
    (h : NeronModelPropertyBundle R K f) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} (ht : Smooth t)
    (v : SchemeHomOver (pullback.snd t (specGenericFibreInclusion R K))
      (pullback.snd f (specGenericFibreInclusion R K))) :
    ∃! φ : SchemeHomOver t f, genericFibreRestrict R K f t φ = v := by
  obtain ⟨a, ha⟩ := (h.neronMapping T t ht).2 v
  exact ⟨a, ha, fun b hb => (h.neronMapping T t ht).1 (hb.trans ha.symm)⟩

end Extension

section Restriction

variable {R K}

/-- Generic-fibre restriction is the usual map between the actual pullback schemes. -/
theorem genericFibreRestrict_coe_eq_pullbackMap
    (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))
    (φ : SchemeHomOver g f)
    (eq₁ : g ≫ 𝟙 (Spec (CommRingCat.of R)) = φ.val ≫ f)
    (eq₂ : specGenericFibreInclusion R K ≫ 𝟙 (Spec (CommRingCat.of R)) =
      𝟙 (Spec (CommRingCat.of K)) ≫ specGenericFibreInclusion R K) :
    (genericFibreRestrict R K f g φ).val =
      pullback.map g (specGenericFibreInclusion R K) f (specGenericFibreInclusion R K)
        φ.val (𝟙 (Spec (CommRingCat.of K))) (𝟙 (Spec (CommRingCat.of R))) eq₁ eq₂ :=
  fibreRestrictAlong_coe_eq_pullbackMap (specGenericFibreInclusion R K) f g φ eq₁ eq₂

end Restriction

/-- An isomorphism over the base has bijective restriction on relative morphisms. -/
theorem genericFibreRestrict_bijective_of_isIso
    (f : X ⟶ Spec (CommRingCat.of R)) [IsIso f]
    (g : Y ⟶ Spec (CommRingCat.of R)) :
    Function.Bijective (genericFibreRestrict R K f g) := by
  let sectionMap : SchemeHomOver g f :=
    ⟨g ≫ inv f, by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  have unique := subsingleton_schemeHomOver_of_mono
    (pullback.snd g (specGenericFibreInclusion R K))
    (pullback.snd f (specGenericFibreInclusion R K))
  refine ⟨?_, fun v => ⟨sectionMap, unique.allEq _ v⟩⟩
  intro a b _
  exact Subtype.ext ((cancel_mono f).mp (a.property.trans b.property.symm))

/-- The mapping property holds for a scheme isomorphic to its base. -/
theorem neronUniqueExtension_of_isIso
    (f : X ⟶ Spec (CommRingCat.of R)) [IsIso f] :
    NeronUniqueExtension R K f :=
  fun _ t _ => genericFibreRestrict_bijective_of_isIso R K f t

end NeronModelInfra

end
