/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Properties

/-! # Injectivity of the projection of a graph with a single missing section -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- A separated morphism which is an open immersion on a dense open chart
has no additional points over the image of that chart. -/
private theorem mem_range_of_open_chart
    {U Z X : Scheme.{u}} [IsIntegral Z] (j : U ⟶ Z) [IsOpenImmersion j]
    (p : Z ⟶ X) [IsSeparated p] (a : U ⟶ X) [IsOpenImmersion a] (h : j ≫ p = a)
    (z : Z) (hz : p z ∈ Set.range a) : z ∈ Set.range j := by
  let r := pullback.fst p a
  let s := pullback.snd p a
  let t : U ⟶ pullback p a :=
    pullback.lift j (𝟙 U) (h.trans (Category.id_comp a).symm)
  have ht : t ≫ r = j := pullback.lift_fst ..
  have ht' : t ≫ s = 𝟙 U := pullback.lift_snd ..
  have : IsClosedImmersion (t ≫ s) := by rw [ht']; infer_instance
  have : IsClosedImmersion t := IsClosedImmersion.of_comp t s
  have : IsOpenImmersion (t ≫ r) := by rw [ht]; infer_instance
  have : IsOpenImmersion t := IsOpenImmersion.of_comp t r
  have hmem : z ∈ Set.range (pullback.fst p a) := by
    rw [Scheme.Pullback.range_fst]
    exact hz
  obtain ⟨v, rfl⟩ := hmem
  have : Nonempty (pullback p a : Scheme) := ⟨v⟩
  have : IsIntegral (pullback p a : Scheme) := isIntegral_of_isOpenImmersion r
  have hcl : IsClopen (Set.range t) :=
    ⟨t.isClosedEmbedding.isClosed_range, t.isOpenEmbedding.isOpen_range⟩
  have hsurj := Set.range_eq_univ.mp (hcl.eq_univ ⟨t (s v), Set.mem_range_self _⟩)
  obtain ⟨u, rfl⟩ := hsurj v
  exact ⟨u, (congrArg (fun f : U ⟶ Z => f u) ht).symm⟩

/-- A point of a fibre product whose second projection lies on a given section
is determined by its first projection. -/
private theorem pullback_point_on_section
    {S X Y : Scheme.{u}} (c : X ⟶ S) (d : Y ⟶ S) (t : S ⟶ Y) (ht : t ≫ d = 𝟙 S)
    (z : ↥(pullback c d : Scheme)) (hz : pullback.snd c d z ∈ Set.range t) :
    let e : X ⟶ pullback c d := pullback.lift (𝟙 X) (c ≫ t)
      (by rw [Category.id_comp, Category.assoc, ht, Category.comp_id])
    e (pullback.fst c d z) = z := by
  intro e
  let r := pullback.fst (pullback.snd c d) t
  let s := pullback.snd (pullback.snd c d) t
  have hr : r ≫ pullback.snd c d = s ≫ t := pullback.condition
  have hb : r ≫ pullback.fst c d ≫ c = s := by
    rw [pullback.condition, ← Category.assoc, hr, Category.assoc, ht, Category.comp_id]
  have he : (r ≫ pullback.fst c d) ≫ e = r := by
    apply pullback.hom_ext
    · rw [Category.assoc, show e ≫ pullback.fst c d = 𝟙 X from pullback.lift_fst ..,
        Category.comp_id]
    · rw [Category.assoc, show e ≫ pullback.snd c d = c ≫ t from pullback.lift_snd ..,
        ← Category.assoc, Category.assoc r, hb, hr]
  have hm : z ∈ Set.range (pullback.fst (pullback.snd c d) t) := by
    rw [Scheme.Pullback.range_fst]
    exact hz
  obtain ⟨v, rfl⟩ := hm
  exact congrArg (fun f : pullback (pullback.snd c d) t ⟶ pullback c d => f v) he

/-- Both projections of the graph identify the given dense open with an
open subscheme. If the complement on the right is a section, the left
projection is injective on the whole graph. -/
theorem injective_projection_of_section_complement
    {S X Y U Z : Scheme.{u}} [IsIntegral Z]
    (c : X ⟶ S) (d : Y ⟶ S) [IsSeparated c] [IsSeparated d]
    (ι : Z ⟶ pullback c d) [IsClosedImmersion ι]
    (j : U ⟶ Z) [IsOpenImmersion j]
    (a : U ⟶ X) (b : U ⟶ Y) [IsOpenImmersion a] [IsOpenImmersion b]
    (ha : j ≫ ι ≫ pullback.fst c d = a) (hb : j ≫ ι ≫ pullback.snd c d = b)
    (t : S ⟶ Y) (ht : t ≫ d = 𝟙 S) (hy : (Set.range b)ᶜ ⊆ Set.range t) :
    Function.Injective (ι ≫ pullback.fst c d) := by
  let p := ι ≫ pullback.fst c d
  let q := ι ≫ pullback.snd c d
  have hmissing (z : Z) (hz : p z ∉ Set.range a) : q z ∈ Set.range t := by
    apply hy
    intro h
    obtain ⟨u, rfl⟩ := mem_range_of_open_chart j q b hb z h
    exact hz ⟨u, (congrArg (fun f : U ⟶ X => f u) ha).symm⟩
  intro x y hxy
  change p x = p y at hxy
  by_cases h : p x ∈ Set.range a
  · have h' : p y ∈ Set.range a := hxy ▸ h
    obtain ⟨u, rfl⟩ := mem_range_of_open_chart j p a ha x h
    obtain ⟨v, rfl⟩ := mem_range_of_open_chart j p a ha y h'
    change (j ≫ ι ≫ pullback.fst c d) u = (j ≫ ι ≫ pullback.fst c d) v at hxy
    rw [ha] at hxy
    exact congrArg j (a.isOpenEmbedding.injective hxy)
  · have h' : p y ∉ Set.range a := hxy ▸ h
    have hx := pullback_point_on_section c d t ht (ι x) (hmissing x h)
    have hy' := pullback_point_on_section c d t ht (ι y) (hmissing y h')
    let e : X ⟶ pullback c d := pullback.lift (𝟙 X) (c ≫ t)
      (by rw [Category.id_comp, Category.assoc, ht, Category.comp_id])
    apply ι.isClosedEmbedding.injective
    exact hx.symm.trans ((congrArg e hxy).trans hy')

end AlgebraicGeometry
