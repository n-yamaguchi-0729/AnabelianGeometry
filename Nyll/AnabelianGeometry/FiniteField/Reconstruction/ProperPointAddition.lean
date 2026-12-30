/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ProperPointRelation

/-!
# Addition of properly parametrized relations on groups of points
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace AnabelianGeometry.FiniteField

universe u

variable {K : Type u} [Field K] {J H T U : Scheme.{u}} {j : J ⟶ Spec (.of K)}
  {h : H ⟶ Spec (.of K)} {t : T ⟶ Spec (.of K)} {u' : U ⟶ Spec (.of K)}
  {A B : Type*} [Add A] [Add B]

/-- Addition of the two coordinates of a relation. -/
def pairRelationSum (R S : A → B → Prop) (x : A) (y : B) : Prop :=
  ∃ x₁ y₁ x₂ y₂, R x₁ y₁ ∧ S x₂ y₂ ∧ x₁ + x₂ = x ∧ y₁ + y₂ = y

variable {a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j}
  {b : B ≃ SchemeHomOver (𝟙 (Spec (.of K))) h}

private theorem exists_point_add_map (m : pullback j j ⟶ J)
    (hm : m ≫ j = pullback.fst j j ≫ j)
    (ha : ∀ x y, (a (x + y)).val =
      pullback.lift (a x).val (a y).val ((a x).property.trans (a y).property.symm) ≫ m)
    {f : T ⟶ J} {g : U ⟶ J} (hf : f ≫ j = t) (hg : g ≫ j = u') :
    ∃ k : pullback t u' ⟶ J, k ≫ j = pullback.fst t u' ≫ t ∧
      ∀ (p : Spec (.of K) ⟶ pullback t u') (x y : A),
      p ≫ pullback.fst t u' ≫ f = (a x).val →
      p ≫ pullback.snd t u' ≫ g = (a y).val → p ≫ k = (a (x + y)).val := by
  have hfg : (pullback.fst t u' ≫ f) ≫ j = (pullback.snd t u' ≫ g) ≫ j := by
    rw [Category.assoc, Category.assoc, hf, hg, pullback.condition]
  let d := pullback.lift _ _ hfg
  refine ⟨d ≫ m, ?_, fun p x y hx hy => ?_⟩
  · unfold d
    rw [Category.assoc, hm, pullback.lift_fst_assoc, Category.assoc, hf]
  rw [ha, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · unfold d
    rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hx]
  · unfold d
    rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hy]

omit [Add A] in
private theorem point_class_of_map {f : T ⟶ J} (hf : f ≫ j = t)
    (p : SchemeHomOver (𝟙 (Spec (.of K))) t) (a : A ≃ SchemeHomOver (𝟙 (Spec (.of K))) j) :
    ∃ x, p.val ≫ f = (a x).val := by
  let q : SchemeHomOver (𝟙 (Spec (.of K))) j :=
    ⟨p.val ≫ f, by rw [Category.assoc, hf, p.property]⟩
  exact ⟨a.symm q, congrArg Subtype.val (a.apply_symm_apply q).symm⟩

/-- Adding two parametrized relations on the groups of rational points
is realized on the fiber product of the parameter schemes. -/
theorem ProperPointRelation.add {R S : A → B → Prop}
    (hr : ProperPointRelation a b R) (hs : ProperPointRelation a b S)
    (m : pullback j j ⟶ J) (n : pullback h h ⟶ H)
    (hm : m ≫ j = pullback.fst j j ≫ j) (hn : n ≫ h = pullback.fst h h ≫ h)
    (ha : ∀ x y, (a (x + y)).val =
      pullback.lift (a x).val (a y).val ((a x).property.trans (a y).property.symm) ≫ m)
    (hb : ∀ x y, (b (x + y)).val =
      pullback.lift (b x).val (b y).val ((b x).property.trans (b y).property.symm) ≫ n) :
    ProperPointRelation a b (pairRelationSum R S) := by
  obtain ⟨T, t, ht, f, g, hf, hg, hr⟩ := hr
  obtain ⟨U, u, hu, i, k, hi, hk, hs⟩ := hs
  obtain ⟨l, hl, hL⟩ := exists_point_add_map m hm ha hf hi
  obtain ⟨r, hr', hR⟩ := exists_point_add_map n hn hb hg hk
  refine ⟨_, pullback.fst t u ≫ t, inferInstance, l, r, hl, hr', fun x y => ?_⟩
  constructor
  · rintro ⟨x₁, y₁, x₂, y₂, h₁, h₂, rfl, rfl⟩
    obtain ⟨p, hp, hp'⟩ := (hr x₁ y₁).mp h₁
    obtain ⟨q, hq, hq'⟩ := (hs x₂ y₂).mp h₂
    let v := pullback.lift p.val q.val (p.property.trans q.property.symm)
    refine ⟨⟨v, by unfold v; rw [pullback.lift_fst_assoc, p.property]⟩,
      hL v x₁ x₂ ?_ ?_, hR v y₁ y₂ ?_ ?_⟩
    · unfold v
      rw [pullback.lift_fst_assoc, hp]
    · unfold v
      rw [pullback.lift_snd_assoc, hq]
    · unfold v
      rw [pullback.lift_fst_assoc, hp']
    · unfold v
      rw [pullback.lift_snd_assoc, hq']
  · rintro ⟨v, hx, hy⟩
    let p : SchemeHomOver (𝟙 (Spec (.of K))) t :=
      ⟨v.val ≫ pullback.fst t u, by rw [Category.assoc, v.property]⟩
    let q : SchemeHomOver (𝟙 (Spec (.of K))) u :=
      ⟨v.val ≫ pullback.snd t u, by rw [Category.assoc, ← pullback.condition, v.property]⟩
    obtain ⟨x₁, hp⟩ := point_class_of_map hf p a
    obtain ⟨y₁, hp'⟩ := point_class_of_map hg p b
    obtain ⟨x₂, hq⟩ := point_class_of_map hi q a
    obtain ⟨y₂, hq'⟩ := point_class_of_map hk q b
    refine ⟨x₁, y₁, x₂, y₂, (hr _ _).mpr ⟨p, hp, hp'⟩, (hs _ _).mpr ⟨q, hq, hq'⟩,
      a.injective (Subtype.ext ?_), b.injective (Subtype.ext ?_)⟩
    · exact (hL v.val x₁ x₂ ((Category.assoc _ _ _).symm.trans hp)
        ((Category.assoc _ _ _).symm.trans hq)).symm.trans hx
    · exact (hR v.val y₁ y₂ ((Category.assoc _ _ _).symm.trans hp')
        ((Category.assoc _ _ _).symm.trans hq')).symm.trans hy

end AnabelianGeometry.FiniteField
