/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Modules.Frames.FrameBridge

import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteToOrderedAffineCoverIff
import Nyll.SchemeTheory.Cohomology.Cech.ModuleSheafH0

/-! # Global sections and zeroth cohomology of two affine charts -/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-- Zeroth cohomology of the two-chart complex is identified with the original global sections
by their restrictions to the two opens. -/
theorem exists_linearEquiv_sectionsOf_H0
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (M : X.Modules) :
    letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom c M ⊤
    ∃ e : Γ(M, ⊤) ≃ₗ[R] (𝒱.sectionsOf c M).H0, ∀ s : Γ(M, ⊤),
      ((e s : (𝒱.sectionsOf c M).M0 × (𝒱.sectionsOf c M).M1)) =
        (M.presheaf.map (homOfLE (le_top : 𝒱.U0 ≤ ⊤)).op s,
          M.presheaf.map (homOfLE (le_top : 𝒱.U1 ≤ ⊤)).op s) := by
  let K := 𝒱.toOrderedAffineCover
  let F := Scheme.Modules.toOModulePresheaf c M
  let e := Scheme.Modules.globalSectionsCechH0Equiv c M K
  refine ⟨e.trans (F.twoChartH0Equiv 𝒱), fun s => ?_⟩
  change (F.twoChartH0Equiv 𝒱 (e s)).val = _
  rw [OModulePresheaf.twoChartH0Equiv_apply]
  apply Prod.ext
  · change F.res (𝒱.inter_idx0 ⟨0⟩).ge (F.res le_top s) = F.res le_top s
    exact F.res_res _ _ s
  · change F.res (𝒱.inter_idx0 ⟨1⟩).ge (F.res le_top s) = F.res le_top s
    exact F.res_res _ _ s

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
