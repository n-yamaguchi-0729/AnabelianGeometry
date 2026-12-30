/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.FrameBridge
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalProperties.Invertible
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial

import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankSections


public import Nyll.SchemeTheory.Modules.Sections.RankAtStalkSectionsEqOne
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import StacksFrontier.Algebra.Module.Projective.Invertible

/-! # Projectivity of sections of locally trivial modules on affine opens -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem invertible_affine_sections {X : Scheme.{u}} {M : X.Modules}
    (line : IsInvertible M) (U : X.affineOpens) :
    Module.Invertible Γ(X, U.val) Γ(M, U.val) := by
  obtain ⟨⟨finite, proj⟩, rank⟩ := affine_line_data M line.exists_trivialization U
  exact invertible_of_finite_projective_rankAtStalk_one rank

theorem projective_sections_of_locallyTrivial
    {X : Scheme.{u}} (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (U : X.affineOpens) :
    Module.Projective Γ(X, U.val) Γ(M, U.val) :=
  (affine_line_data M htriv U).1.2

end AlgebraicGeometry.Scheme.Modules
