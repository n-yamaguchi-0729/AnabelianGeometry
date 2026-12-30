/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Modules.FiniteType.FiniteBySectionsFinite
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.FiniteBySectionsFinite

/-! # Finiteness from sections of the unit module -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace FiniteBySections

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProper f]

omit [IsProper f] in
theorem unit_iff_isFinite :
    FiniteBySections (SheafOfModules.unit X.ringCatSheaf : X.Modules) f ↔ IsFinite f :=
  ⟨isFinite_of_unit f, fun _finite => of_isFinite f _ (IsInvertible.unit X)⟩

omit [IsProper f] in
theorem of_finiteBySections_unit
    (h𝒪 : FiniteBySections (SheafOfModules.unit X.ringCatSheaf : X.Modules) f)
    (M : X.Modules) (hM : IsInvertible M) : FiniteBySections M f := by
  have := (unit_iff_isFinite f).mp h𝒪
  exact of_isFinite f M hM

end FiniteBySections

end AlgebraicGeometry.Scheme.Modules
