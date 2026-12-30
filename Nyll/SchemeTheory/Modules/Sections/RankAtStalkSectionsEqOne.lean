/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.FrameBridge
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial

import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankSections


/-! # Rank-one stalks and sections -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On an affine chart a line bundle determines a finite projective
module whose rank function is the constant one. -/
theorem affine_line_data {X : Scheme.{u}} (M : X.Modules)
    (models : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧
      Nonempty ((pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (U : X.affineOpens) :
    (Module.Finite Γ(X, U.val) Γ(M, U.val) ∧ Module.Projective Γ(X, U.val) Γ(M, U.val)) ∧
      Module.rankAtStalk (R := Γ(X, U.val)) Γ(M, U.val) = Function.const _ 1 := by
  have qc := isQuasicoherent_of_locallyTrivial M models
  have rank := isFiniteLocallyFreeOfRank_one_of_locallyTrivial M models
  have free := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree M 1
  exact ⟨AlgebraicGeometry.SheafOfModules.module_finite_and_projective_sections M U,
    funext (AlgebraicGeometry.SheafOfModules.rankAtStalk_sections M 1 U)⟩

theorem rankAtStalk_sections_eq_one_of_locallyTrivial
    {X : Scheme.{u}} (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (U : X.affineOpens) (𝔭 : PrimeSpectrum Γ(X, U.val)) :
    Module.rankAtStalk (R := Γ(X, U.val)) Γ(M, U.val) 𝔭 = 1 :=
  congrFun (affine_line_data M htriv U).2 𝔭

end AlgebraicGeometry.Scheme.Modules
