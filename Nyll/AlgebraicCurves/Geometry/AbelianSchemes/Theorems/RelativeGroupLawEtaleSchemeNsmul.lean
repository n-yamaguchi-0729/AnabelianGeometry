/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallyEtaleFormallySmooth
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFormallyUnramifiedSchemeNsmulIsUnit
public import Mathlib.Tactic.Algebraize

/-! # An étale criterion for a map between smooth schemes -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra TopologicalSpace

namespace AlgebraicGeometry

/-- Keep the middle algebra fixed and refine only the last algebra. -/
private theorem etaleOnSmoothChart {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (d : ℕ) (a : A →+* B) (b : B →+* C)
    (ha : a.IsStandardSmoothOfRelativeDimension d)
    (hb : b.FormallyUnramified)
    (hc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (b.comp a)) :
    b.Etale := by
  obtain ⟨cover, span, chart⟩ := hc
  refine RingHom.Etale.ofLocalizationSpanTarget b cover span ?_
  intro c
  let D := Localization.Away c.val
  let h : B →+* D := (algebraMap C D).comp b
  have hs : (h.comp a).IsStandardSmoothOfRelativeDimension d := chart c.val c.property
  have hu : h.FormallyUnramified :=
    hb.comp (RingHom.FormallyUnramified.holdsForLocalizationAway D c.val)
  change h.Etale
  algebraize [a, h, h.comp a]
  exact Algebra.Etale.of_formallyUnramified_of_isStandardSmoothOfRelativeDimension
    (R := A) (S := B) (T := D) d

/-- Around the image point take a standard smooth chart of the specified
dimension. Any affine source neighborhood over that chart suffices. -/
theorem scheme_etale_of_formallyUnramified_of_smoothOfRelativeDimension
    {X Y Z : Scheme.{u}} (n : ℕ) {f : X ⟶ Y} {g : Y ⟶ Z}
    (h1 : SmoothOfRelativeDimension n (f ≫ g)) (h2 : SmoothOfRelativeDimension n g)
    (h3 : FormallyUnramified f) : Etale f := by
  have localize : RingHom.HoldsForLocalizationAway.{u} @RingHom.Etale := by
    intro A B _ _ _ r _
    rw [RingHom.etale_algebraMap]
    exact Algebra.Etale.of_isLocalizationAway r
  rw [HasRingHomProperty.iff_exists_appLE (P := @Etale)
    (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway localize).1]
  intro x
  obtain ⟨U, hU, V, hV, hx, e, std⟩ :=
    h2.exists_isStandardSmoothOfRelativeDimension (f x)
  obtain ⟨W, hW, hw, j⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ f ⁻¹ᵁ V from hx)
  refine ⟨⟨V, hV⟩, ⟨W, hW⟩, hw, j, etaleOnSmoothChart n _ _ std
    (HasRingHomProperty.appLE @FormallyUnramified f h3 ⟨V, hV⟩ ⟨W, hW⟩ j) ?_⟩
  rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
  exact HasRingHomProperty.appLE (@SmoothOfRelativeDimension n) (f ≫ g) h1 ⟨U, hU⟩ ⟨W, hW⟩ _

end AlgebraicGeometry

namespace GoodReductionJacobian.RelativeGroupLaw

theorem etale_schemeNsmul_of_isUnit_of_smoothOfRelativeDimension
    {R : Type u} [CommRing R] [IsLocalRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (d : ℕ) [SmoothOfRelativeDimension d f]
    (n : ℕ) (hn : IsUnit (n : R)) :
    Etale (G.schemeNsmul n) := by
  refine scheme_etale_of_formallyUnramified_of_smoothOfRelativeDimension (g := f)
    d ?_ inferInstance (G.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing hcomm n hn)
  rwa [G.schemeNsmul_over]

end GoodReductionJacobian.RelativeGroupLaw
