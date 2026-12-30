/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivH1SectionsOf

/-! # Independence of vanishing first Čech cohomology for a two-affine-open cover -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-- Vanishing of first cohomology transfers from one two-affine-open cover to another. -/
theorem subsingleton_H1_sectionsOf_of_subsingleton_H1
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) [IsSeparated c]
    (M : X.Modules)
    (htriv : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj M ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (𝒱 𝒱' : X.TwoAffineOpenCover) (h : Subsingleton (𝒱'.sectionsOf c M).H1) :
    Subsingleton (𝒱.sectionsOf c M).H1 := by
  obtain ⟨e⟩ := nonempty_linearEquiv_H1_sectionsOf_of_isSeparated c M htriv 𝒱 𝒱'
  exact e.toEquiv.subsingleton_congr.mpr h

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
