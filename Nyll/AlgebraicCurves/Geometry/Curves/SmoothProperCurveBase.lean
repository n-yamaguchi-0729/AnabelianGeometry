/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Fiber
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover

/-! # Graph sections and scalar extension of pointed curves -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry

section Projections

variable {X Y S : Scheme.{u}}

instance SmoothOfRelativeDimension.smooth_one (f : X ⟶ S)
    [SmoothOfRelativeDimension 1 f] : Smooth f :=
  SmoothOfRelativeDimension.smooth 1 f

private abbrev smoothAtDimension (n : ℕ) : MorphismProperty Scheme.{u} :=
  fun {_ _} h => SmoothOfRelativeDimension n h

instance SmoothOfRelativeDimension.pullback_fst (n : ℕ) (f : X ⟶ S) (g : Y ⟶ S)
    [hg : SmoothOfRelativeDimension n g] : SmoothOfRelativeDimension n (pullback.fst f g) := by
  have : (smoothAtDimension n).IsStableUnderBaseChange :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  exact (smoothAtDimension n).pullback_fst f g hg

instance SmoothOfRelativeDimension.pullback_snd (n : ℕ) (f : X ⟶ S) (g : Y ⟶ S)
    [hf : SmoothOfRelativeDimension n f] : SmoothOfRelativeDimension n (pullback.snd f g) := by
  have : (smoothAtDimension n).IsStableUnderBaseChange :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  exact (smoothAtDimension n).pullback_snd f g hf

instance SmoothOfRelativeDimension.fiberToSpecResidueField (n : ℕ) (f : X ⟶ S)
    [SmoothOfRelativeDimension n f] (s : S) :
    SmoothOfRelativeDimension n (f.fiberToSpecResidueField s) :=
  SmoothOfRelativeDimension.pullback_snd n f (S.fromSpecResidueField s)

instance IsProper.fiberToSpecResidueField (f : X ⟶ S) [hf : IsProper f] (s : S) :
    IsProper (f.fiberToSpecResidueField s) := by
  have : MorphismProperty.IsStableUnderBaseChange (@IsProper : MorphismProperty Scheme.{u}) :=
    IsProper.isStableUnderBaseChange
  change IsProper (pullback.snd f (S.fromSpecResidueField s))
  infer_instance

end Projections

namespace SmoothProperCurve

/-- Any point over a test scheme gives a section on that test scheme. -/
def graphOfPoint {X S T : Scheme.{u}} {p : X ⟶ S} {t : T ⟶ S}
    (x : SchemeHomOver t p) : SchemeHomOver (𝟙 T) (pullback.snd p t) :=
  ⟨pullback.lift x.val (𝟙 T) (x.property.trans (Category.id_comp t).symm),
    pullback.lift_snd _ _ _⟩

variable (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
  (T : Type u) [CommRing T] [Algebra R T]

/-- Map of spectra induced by extension of scalars. -/
abbrev specMap := Scheme.TwoAffineOpenCover.specMap R T

/-- Structure map of the base-changed curve. -/
abbrev baseChange := pullback.snd c (specMap R T)

variable {R c}

/-- Section obtained by base change. -/
def sectionBaseChange (ε : SchemeHomOver (𝟙 _) c) : SchemeHomOver (𝟙 _) (baseChange R c T) :=
  graphOfPoint (NeronModelInfra.schemeHomOverComp
    (show SchemeHomOver (specMap R T) (𝟙 _) from ⟨specMap R T, Category.comp_id _⟩) ε)

@[simp] theorem sectionBaseChange_coe_snd (ε : SchemeHomOver (𝟙 _) c) :
    (sectionBaseChange T ε).val ≫ pullback.snd c (specMap R T) = 𝟙 _ :=
  (sectionBaseChange T ε).property

@[simp] theorem sectionBaseChange_coe_fst (ε : SchemeHomOver (𝟙 _) c) :
    (sectionBaseChange T ε).val ≫ pullback.fst c (specMap R T) = specMap R T ≫ ε.val := by
  simp only [sectionBaseChange, graphOfPoint, pullback.lift_fst,
    NeronModelInfra.schemeHomOverComp_coe]

instance isIntegral_pullback_Spec_field [h : GeometricallyIntegral c] {K : Type u} [Field K]
    (ξ : Spec (.of K) ⟶ Spec (.of R)) : IsIntegral (pullback c ξ) :=
  h.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback c ξ)

end SmoothProperCurve

end AlgebraicGeometry
