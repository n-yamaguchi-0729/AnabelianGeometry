/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.Tactic.CategoryTheory.Reassoc

import Nyll.SchemeTheory.Morphisms.AppLECongr

/-! # Detecting equality of maps along a section -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A section detects equality on each affine chart where the images fit
in a common affine open. -/
theorem eq_on_preimage_of_section {X B Y : Scheme.{u}} (p : X ⟶ B) (ε : B ⟶ X)
    (split : ε ≫ p = 𝟙 B)
    (onto : ∀ U : B.Opens, IsAffineOpen U → Function.Surjective (p.app U))
    (g f : X ⟶ Y) (same : ε ≫ g = ε ≫ f)
    (U : B.Opens) (hu : IsAffineOpen U) (V : Y.Opens) (aff : IsAffineOpen V)
    (hg : p ⁻¹ᵁ U ≤ g ⁻¹ᵁ V) (hf : p ⁻¹ᵁ U ≤ f ⁻¹ᵁ V) :
    (p ⁻¹ᵁ U).ι ≫ g = (p ⁻¹ᵁ U).ι ≫ f := by
  have he : U ≤ ε ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    change U ≤ (ε ≫ p) ⁻¹ᵁ U
    rw [split]
    exact le_rfl
  have sub : U ≤ (ε ≫ f) ⁻¹ᵁ V := fun z hz => hf (he hz)
  let r := ε.appLE (p ⁻¹ᵁ U) U he
  have left : p.app U ≫ r = 𝟙 _ := by
    rw [Scheme.Hom.app_eq_appLE]
    exact (Scheme.Hom.appLE_comp_appLE ε p U _ U le_rfl he).trans
      ((Scheme.Hom.appLE_congr_hom split U U _ le_rfl).trans
        ((Scheme.Hom.appLE_eq_app (𝟙 B)).trans (Scheme.Hom.id_app U)))
  have inj : Function.Injective r := by
    intro a b hab
    obtain ⟨a, rfl⟩ := onto U hu a
    obtain ⟨b, rfl⟩ := onto U hu b
    change (p.app U ≫ r) a = (p.app U ≫ r) b at hab
    rw [left] at hab
    exact congrArg (p.app U) (show a = b from hab)
  have agree : g.appLE V _ hg ≫ r = f.appLE V _ hf ≫ r :=
    (Scheme.Hom.appLE_comp_appLE ε g V _ U hg he).trans
      ((Scheme.Hom.appLE_congr_hom same V U _ sub).trans
        (Scheme.Hom.appLE_comp_appLE ε f V _ U hf he).symm)
  rw [← Scheme.Hom.resLE_comp_ι _ hg, ← Scheme.Hom.resLE_comp_ι _ hf]
  congr 1
  let _ : IsAffine V := aff
  apply ext_of_isAffine
  simp only [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
  congr 2
  ext z
  apply inj
  exact ConcreteCategory.congr_hom agree z

private theorem detectAlongSection {X B Y : Scheme.{u}} (p : X ⟶ B) (ε : B ⟶ X)
    (split : ε ≫ p = 𝟙 B)
    (onto : ∀ U : B.Opens, IsAffineOpen U → Function.Surjective (p.app U))
    (g f : X ⟶ Y) (same : ε ≫ g = ε ≫ f) (points : ∀ x, g x = f x)
    (constant : ∀ x, g x = f (ε (p x))) : g = f := by
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨V, aff, inside, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (x := g x) (U := ⊤) trivial
  have base : p x ∈ (ε ≫ f) ⁻¹ᵁ V := by
    change f (ε (p x)) ∈ V
    rw [← constant x]
    exact inside
  obtain ⟨U, hu, mem, sub⟩ := exists_isAffineOpen_mem_and_subset base
  have hg : p ⁻¹ᵁ U ≤ g ⁻¹ᵁ V := by
    intro y hy
    change g y ∈ V
    rw [constant]
    exact sub hy
  have hf : p ⁻¹ᵁ U ≤ f ⁻¹ᵁ V := by
    intro y hy
    change f y ∈ V
    rw [← points]
    exact hg hy
  exact ⟨p ⁻¹ᵁ U, mem, eq_on_preimage_of_section p ε split onto g f same U hu V aff hg hf⟩

theorem comp_section_comp_eq_of_isClosedMap_of_surjective_app
    {X B Y : Scheme.{u}} (p : X ⟶ B) (ε : B ⟶ X) (hε : ε ≫ p = 𝟙 B)
    (_hp : IsClosedMap p)
    (hH0 : ∀ U : B.Opens, IsAffineOpen U → Function.Surjective (p.app U))
    (f : X ⟶ Y) (hf : ∀ x : X, f (ε (p x)) = f x) :
    p ≫ ε ≫ f = f :=
  detectAlongSection p ε hε hH0 (p ≫ ε ≫ f) f
    (by rw [← Category.assoc, hε, Category.id_comp]) hf (fun _ => rfl)

end AlgebraicGeometry
