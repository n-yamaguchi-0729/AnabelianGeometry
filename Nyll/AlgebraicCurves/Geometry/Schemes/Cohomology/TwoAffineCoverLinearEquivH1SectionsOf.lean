/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverOf
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections

import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesOrderEmbedding
import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteToOrderedAffineCoverIff
import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentModules

/-! # Independence of first Čech cohomology for a two-affine-open cover -/

public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-- The first cohomology modules computed with two different two-affine-open covers are
linearly equivalent. -/
theorem nonempty_linearEquiv_H1_sectionsOf_of_isSeparated
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) [IsSeparated c]
    (M : X.Modules)
    (htriv : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
      Nonempty ((Scheme.Modules.pullback W.ι).obj M ≅ SheafOfModules.unit W.toScheme.ringCatSheaf))
    (𝒱 𝒱' : X.TwoAffineOpenCover) :
    Nonempty ((𝒱.sectionsOf c M).H1 ≃ₗ[R] (𝒱'.sectionsOf c M).H1) := by
  let F := toOModulePresheaf c M
  have hF := OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial c M htriv
  obtain ⟨e⟩ := (OModulePresheaf.nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated
    c M hF 𝒱.toOrderedAffineCover 𝒱'.toOrderedAffineCover).2 0
  exact ⟨((F.twoChartHSuccZeroEquiv 𝒱).symm.trans e).trans (F.twoChartHSuccZeroEquiv 𝒱')⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
