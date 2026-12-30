/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts
public import Nyll.AlgebraicCurves.Geometry.Schemes.Affine.SubsetBasicOpenOrDisjoint
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealEqSpan

/-! # Vanishing on an irreducible subset of a projective fibre -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory TopologicalSpace

namespace AlgebraicGeometry

open Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

theorem Scheme.Modules.ProjPresentation.subset_support_zeroSchemeIdeal_or_disjoint
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
      [IsProper t]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) {N : ℕ} (𝔓 : M.ProjPresentation t N)
    (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z)
    (y : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) (_hy : IsClosed ({y} : Set _))
    (hZy : Z ⊆ 𝔓.toProj.base ⁻¹' {y}) (s : 𝟙_ X.Modules ⟶ M) :
    Z ⊆ (Scheme.Modules.zeroSchemeIdeal s).support ∨ Disjoint Z (Scheme.Modules.zeroSchemeIdeal
      s).support := by
  obtain ⟨z, hz⟩ := hZ'.nonempty
  obtain ⟨i, chart⟩ := Opens.mem_iSup.mp
    (show z ∈ ⨆ i, 𝔓.chartOpen i by rw [𝔓.chartOpen_cover]; exact trivial)
  have contained : Z ⊆ (𝔓.chartOpen i : Set X) := by
    intro w hw
    have eq : 𝔓.toProj.base w = 𝔓.toProj.base z :=
      (show 𝔓.toProj.base w = y from hZy hw).trans (show 𝔓.toProj.base z = y from hZy hz).symm
    change 𝔓.toProj.base w ∈ ProjSpace.standardOpen k N i
    rw [eq]
    exact chart
  let U := 𝔓.chartOpen i
  have frame : IsFrameOn (𝔓.σ i) U := fun A _ k => 𝔓.frame i A k
  obtain ⟨a, eq⟩ := (frame le_top (le_refl U)).surjective (s.app U (unitSection U))
  have test := hM.nonvanishing_in_frame s (frame.map (homOfLE (le_top : U ≤ ⊤))) eq.symm
  rcases Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible k t Z hZ hZ' U
      contained a with full | empty
  · exact Or.inr (Set.disjoint_left.mpr fun w hw => (test w (contained hw)).mpr (full hw))
  · refine Or.inl fun w hw => Classical.byContradiction fun outside => ?_
    exact Set.disjoint_left.mp empty hw ((test w (contained hw)).mp outside)

end AlgebraicGeometry
