/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Disjoint sections and the locus of coincidence

All tests are made in the slice over the base scheme. Two maps to a relative
scheme are apart if no nonempty scheme maps into their equalizer. Equivalently,
their graphs in the base changed scheme have disjoint underlying images.

The comparison uses surjectivity onto compatible pairs of points of a fiber
product of schemes. It does not assume that any of the schemes are reduced.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Configuration

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {X Y T U V : Over S}

/-- Disjointness can be tested by maps from arbitrary nonempty schemes over the base. -/
theorem disjoint_ranges_iff (f : X ⟶ T) (g : Y ⟶ T) :
    Disjoint (Set.range f.left) (Set.range g.left) ↔
      ∀ (W : Over S), Nonempty W.left → ∀ (a : W ⟶ X) (b : W ⟶ Y), a ≫ f ≠ b ≫ g := by
  constructor
  · rintro h W ⟨w⟩ a b e
    have he := congrArg (fun k : W ⟶ T => k.left w) e
    change f.left (a.left w) = g.left (b.left w) at he
    exact Set.disjoint_left.mp h ⟨a.left w, he⟩ ⟨b.left w, rfl⟩
  · intro h
    rw [← Scheme.isEmpty_pullback_iff]
    let W : Over S := Over.mk (pullback.fst f.left g.left ≫ X.hom)
    let a : W ⟶ X := Over.homMk (pullback.fst f.left g.left) rfl
    let b : W ⟶ Y := Over.homMk (pullback.snd f.left g.left) (by
      change _ = pullback.fst f.left g.left ≫ X.hom
      rw [← Over.w f, ← Over.w g, ← Category.assoc, ← Category.assoc, pullback.condition])
    constructor
    intro w
    apply h W ⟨w⟩ a b
    ext1
    exact pullback.condition

/-- Fiberwise distinctness of two relative points, stable under all further tests. -/
def Apart (f g : T ⟶ X) : Prop :=
  ∀ (W : Over S), Nonempty W.left → ∀ k : W ⟶ T, k ≫ f ≠ k ≫ g

theorem Apart.comp {f g : T ⟶ X} (h : Apart f g) (p : U ⟶ T) : Apart (p ≫ f) (p ≫ g) := by
  intro W hw k
  rw [← Category.assoc, ← Category.assoc]
  exact h W hw (k ≫ p)

theorem Apart.symm {f g : T ⟶ X} (h : Apart f g) : Apart g f :=
  fun W hw k => (h W hw k).symm

/-- A map factors through the complement of the coincidence locus precisely
when its two composites are apart. -/
theorem disjoint_equalizer_iff (p : U ⟶ T) (f g : T ⟶ X) :
    Disjoint (Set.range p.left) (Set.range (equalizer.ι f g).left) ↔
      Apart (p ≫ f) (p ≫ g) := by
  rw [disjoint_ranges_iff]
  constructor
  · intro h W hw k e
    rw [← Category.assoc, ← Category.assoc] at e
    exact h W hw k (equalizer.lift (k ≫ p) e) (equalizer.lift_ι _ _).symm
  · intro h W hw a b e
    apply h W hw a
    rw [← Category.assoc, ← Category.assoc, e, Category.assoc, Category.assoc,
      equalizer.condition]

/-- A section of the projection from the relative product to the test scheme. -/
abbrev Section (T X : Over S) :=
  {s : T ⟶ T ⨯ X // s ≫ prod.fst = 𝟙 T}

/-- The graph correspondence, with its inverse given by the second projection. -/
def graphEquiv (T X : Over S) : (T ⟶ X) ≃ Section T X where
  toFun f := ⟨prod.lift (𝟙 T) f, prod.lift_fst _ _⟩
  invFun s := s.val ≫ prod.snd
  left_inv f := prod.lift_snd _ _
  right_inv s := by
    apply Subtype.ext
    exact prod.hom_ext ((prod.lift_fst _ _).trans s.property.symm) (prod.lift_snd _ _)

/-- The ambient space for disjointness is the base changed scheme.
Comparing the images of the two maps in the original total space would be too strong. -/
theorem disjoint_graphs_iff (f g : T ⟶ X) :
    Disjoint (Set.range (graphEquiv T X f).val.left) (Set.range (graphEquiv T X g).val.left) ↔
      Apart f g := by
  rw [disjoint_ranges_iff]
  change (∀ (W : Over S), Nonempty W.left → ∀ (a b : W ⟶ T),
    a ≫ prod.lift (𝟙 T) f ≠ b ≫ prod.lift (𝟙 T) g) ↔ _
  constructor
  · intro h W hw k e
    apply h W hw k k
    apply prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.lift_fst, prod.lift_fst]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, prod.lift_snd]
      exact e
  · intro h W hw a b e
    have hab := congrArg (fun k : W ⟶ T ⨯ X => k ≫ prod.fst) e
    simp only [Category.assoc, prod.lift_fst, Category.comp_id] at hab
    subst b
    have he := congrArg (fun k : W ⟶ T ⨯ X => k ≫ prod.snd) e
    simp only [Category.assoc, prod.lift_snd] at he
    exact h W hw a he

/-- Disjoint sections of a relative family indexed by a set of labels. -/
abbrev Sections (T X : Over S) (ι : Type*) :=
  {s : ι → Section T X // Pairwise fun i j =>
    Disjoint (Set.range (s i).val.left) (Set.range (s j).val.left)}

/-- The same data described using maps into the original family. -/
abbrev Tuple (T X : Over S) (ι : Type*) :=
  {s : ι → (T ⟶ X) // Pairwise fun i j => Apart (s i) (s j)}

/-- The graph correspondence on ordered configurations. -/
def sectionsEquiv (T X : Over S) (ι : Type*) : Tuple T X ι ≃ Sections T X ι where
  toFun s := ⟨fun i => graphEquiv T X (s.val i),
    fun i j h => (disjoint_graphs_iff _ _).mpr (s.property h)⟩
  invFun s := ⟨fun i => (graphEquiv T X).symm (s.val i), by
    intro i j h
    apply (disjoint_graphs_iff _ _).mp
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact s.property h⟩
  left_inv s := Subtype.ext (funext fun i => (graphEquiv T X).symm_apply_apply (s.val i))
  right_inv s := Subtype.ext (funext fun i => (graphEquiv T X).apply_symm_apply (s.val i))

/-- Pull back an ordered tuple along a change of test scheme. -/
def pullTuple {ι : Type*} (p : U ⟶ T) (s : Tuple T X ι) : Tuple U X ι :=
  ⟨fun i => p ≫ s.val i, fun _ _ h => (s.property h).comp p⟩

/-- Pull back each section by taking the graph of its composite to the family. -/
def pullSections {ι : Type*} (p : U ⟶ T) (s : Sections T X ι) : Sections U X ι :=
  sectionsEquiv U X ι (pullTuple p ((sectionsEquiv T X ι).symm s))

theorem pullSections_apply {ι : Type*} (p : U ⟶ T) (s : Sections T X ι) (i : ι) :
    ((pullSections p s).val i).val = prod.lift (𝟙 U) (p ≫ (s.val i).val ≫ prod.snd) := rfl

end Nyll.ModuliOfCurves.Configuration
