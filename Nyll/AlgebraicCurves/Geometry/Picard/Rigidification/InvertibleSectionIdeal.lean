/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInOfPoint

/-! # Invertibility of the ideal of a section -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace AlgebraicGeometry.RelPicard

theorem isInvertible_sectionIdeal_of_range_subset
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)] (hεU : Set.range ε.val ⊆ (U : Set C))
    {V : Scheme.{u}} (u : V ⟶ Spec (CommRingCat.of R)) :
    (sectionIdeal c ε u).IsInvertible :=
  have over : (u ≫ ε.val) ≫ c = u := by rw [Category.assoc, ε.property, Category.comp_id]
  RelEffCartierDiv.isInvertible_I_of_supportedIn U (RelEffCartierDiv.ofPoint c _ over)
    (RelEffCartierDiv.supportedIn_ofPoint _ over U fun x => hεU ⟨u x, rfl⟩)

end AlgebraicGeometry.RelPicard
