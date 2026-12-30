/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.LocalGeometry.Points
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Properly parametrized relations between rational points

Over an algebraically closed field, the image of rational points under a proper
morphism is cut out on rational points by the closed topological image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace AnabelianGeometry.FiniteField

universe u

variable {K : Type u} [Field K] {J H : Scheme.{u}} {j : J ⟶ Spec (.of K)}
  {h : H ⟶ Spec (.of K)} {A B : Type*}

/-- A pair of maps on a proper scheme parametrizing the relation. -/
def ProperPointRelation (a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j)
    (b : B ≃ SchemeHomOver (𝟙 (Spec (.of K))) h) (R : A → B → Prop) : Prop :=
  ∃ (T : Scheme.{u}) (t : T ⟶ Spec (.of K)) (_ : IsProper t)
    (f : T ⟶ J) (g : T ⟶ H), f ≫ j = t ∧ g ≫ h = t ∧
    ∀ x y, R x y ↔ ∃ p : SchemeHomOver (𝟙 _) t,
      p.val ≫ f = (a x).val ∧ p.val ≫ g = (b y).val

variable {a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j}
  {b : B ≃ SchemeHomOver (𝟙 (Spec (.of K))) h} {R : A → B → Prop}

/-- A pair of rational points is itself parametrized by the base. -/
theorem properPointRelation_singleton (a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j)
    (b : B ≃ SchemeHomOver (𝟙 (Spec (.of K))) h) (x : A) (y : B) :
    ProperPointRelation a b (fun u v => u = x ∧ v = y) := by
  refine ⟨_, 𝟙 _, inferInstance, (a x).val, (b y).val, (a x).property,
    (b y).property, fun u v => ?_⟩
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨𝟙 _, Category.id_comp _⟩, Category.id_comp _, Category.id_comp _⟩
  · rintro ⟨p, hu, hv⟩
    have hp := p.property
    rw [Category.comp_id] at hp
    rw [hp, Category.id_comp] at hu hv
    exact ⟨a.injective (Subtype.ext hu.symm), b.injective (Subtype.ext hv.symm)⟩

variable [IsAlgClosed K]

/-- A geometric point in the topological image lifts over the given field
of definition if the field is algebraically closed. -/
theorem lift_point_of_closedPoint_mem_range {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (y : Spec (.of K) ⟶ Y)
    (hy : y (IsLocalRing.closedPoint K) ∈ Set.range f) :
    ∃ x : Spec (.of K) ⟶ X, x ≫ f = y := by
  have : Surjective (pullback.snd f y) := by
    constructor
    intro z
    change z ∈ Set.range (pullback.snd f y)
    rw [Scheme.Pullback.range_snd, Set.mem_preimage,
      show z = IsLocalRing.closedPoint K from Subsingleton.elim _ _]
    exact hy
  obtain ⟨p, hp⟩ := exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed
    (pullback.snd f y) (𝟙 _)
  exact ⟨p ≫ pullback.fst f y, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hp, Category.id_comp]⟩

/-- A proper parametrization yields a closed condition on the pair
of points, with no assumption of injectivity of the parametrization. -/
theorem ProperPointRelation.closed [IsSeparated j] [IsSeparated h]
    (hr : ProperPointRelation a b R) :
    ∃ Z : Set ↥(pullback j h), IsClosed Z ∧ ∀ x y, R x y ↔
      (pullback.lift (a x).val (b y).val
        ((a x).property.trans (b y).property.symm)) (IsLocalRing.closedPoint K) ∈ Z := by
  obtain ⟨T, t, ht, f, g, hf, hg, hr⟩ := hr
  let u := pullback.lift f g (hf.trans hg.symm)
  have hu : u ≫ pullback.fst j h ≫ j = t := by
    unfold u
    rw [pullback.lift_fst_assoc, hf]
  have : IsProper (u ≫ pullback.fst j h ≫ j) := hu.symm ▸ ht
  have : IsProper u := IsProper.of_comp u (pullback.fst j h ≫ j)
  refine ⟨Set.range u, u.isClosedMap.isClosed_range, fun x y => ?_⟩
  rw [hr]
  let v := pullback.lift (a x).val (b y).val ((a x).property.trans (b y).property.symm)
  constructor
  · rintro ⟨p, hp, hq⟩
    have hev : p.val ≫ u = v := by
      apply pullback.hom_ext
      · unfold u v
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hp]
      · unfold u v
        rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hq]
    exact ⟨p.val (IsLocalRing.closedPoint K),
      congrArg (fun w : Spec (.of K) ⟶ pullback j h => w (IsLocalRing.closedPoint K)) hev⟩
  · intro hz
    obtain ⟨p, hp⟩ := lift_point_of_closedPoint_mem_range u v hz
    have e₁ : p ≫ f = (a x).val := by
      have e := congrArg (· ≫ pullback.fst j h) hp
      unfold u v at e
      rwa [Category.assoc, pullback.lift_fst, pullback.lift_fst] at e
    have e₂ : p ≫ g = (b y).val := by
      have e := congrArg (· ≫ pullback.snd j h) hp
      unfold u v at e
      rwa [Category.assoc, pullback.lift_snd, pullback.lift_snd] at e
    exact ⟨⟨p, by rw [← hf, ← Category.assoc, e₁, (a x).property]⟩, e₁, e₂⟩

end AnabelianGeometry.FiniteField
