/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Filtered.Basic
public import StacksFrontier.AlgebraicGeometry.QuasiCompactColimit.Pointwise

/-! # Presenting a ring by stages

Equality only needs to be tested inside a single stage. Directedness lets
the Stacks colimit criterion compare representatives from different stages.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe u

/-- A family covers the target and detects equality after advancing one stage. -/
structure StagePresentation {ι : Type*} [Preorder ι] {A : ι → Type*} {B : Type*}
    (step : ∀ i j, i ≤ j → A i → A j) (leg : ∀ i, A i → B) : Prop where
  /-- The legs commute with transition maps. -/
  commutes : ∀ i j h x, leg j (step i j h x) = leg i x
  /-- Every element is represented at a stage. -/
  covers : ∀ b, ∃ i x, leg i x = b
  /-- Equal images agree at a common later stage. -/
  detects : ∀ i (x y : A i), leg i x = leg i y → ∃ j, ∃ h : i ≤ j, step i j h x = step i j h y

namespace AlgebraicGeometry.Scheme.SectionDirectLimit

variable {ι : Type u} [Preorder ι]
  {G : ι → Type u} [∀ i, CommRing (G i)] (φ : ∀ i j : ι, i ≤ j → G i →+* G j)
  [DirectedSystem G fun i j h => ⇑(φ i j h)]

/-- The underlying diagram of rings. -/
def ringDiagram : ι ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of (G i)
  map {a b} f := CommRingCat.ofHom (φ a b (leOfHom f))
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun x =>
    DirectedSystem.map_self (f := fun i j h => ⇑(φ i j h)) x)
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun x =>
    (DirectedSystem.map_map (f := fun i j h => ⇑(φ i j h)) (leOfHom f) (leOfHom g) x).symm)

variable {R : Type u} [CommRing R] (g : ∀ i, G i →+* R)
  (hR : StagePresentation (fun i j h => ⇑(φ i j h)) fun i => ⇑(g i))

/-- The cocone on the diagram of rings. -/
def ringCocone : Cocone (ringDiagram φ) where
  pt := CommRingCat.of R
  ι.app a := CommRingCat.ofHom (g a)
  ι.naturality a b f := by
    change CommRingCat.ofHom (φ a b (leOfHom f)) ≫ CommRingCat.ofHom (g b) =
      CommRingCat.ofHom (g a) ≫ 𝟙 (CommRingCat.of R)
    rw [Category.comp_id]
    exact CommRingCat.hom_ext (RingHom.ext fun x => hR.commutes a b (leOfHom f) x)

variable [Nonempty ι] [IsDirected ι (· ≤ ·)]

/-- The universal property of the underlying ring cocone. -/
def isColimitRingCocone : IsColimit (ringCocone φ g hR) := by
  refine Stacks.QuasiCompactColimit.isColimitOfJointlySurjective (ringCocone φ g hR) hR.covers ?_
  intro i x y eq
  obtain ⟨j, h, hj⟩ := hR.detects i x y eq
  exact ⟨j, homOfLE h, hj⟩

end AlgebraicGeometry.Scheme.SectionDirectLimit
