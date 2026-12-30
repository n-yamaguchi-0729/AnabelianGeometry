/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataHomProjPreimageBasicOpenEq
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.FiniteSetAffineOpen

/-! # Affine neighbourhoods above a prescribed base open -/

@[expose] public section

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one irrelevant_le_span_X)
open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.SmoothProperCurve


attribute [local instance] MvPolynomial.gradedAlgebra

theorem FiniteMapData.exists_isAffineOpen_le_preimage_of_finset
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} (𝔉 : SmoothProperCurve.FiniteMapData c ε)
    (V : (Spec (CommRingCat.of R)).affineOpens) (F : Finset C)
    (hF : ∀ x ∈ F, c x ∈ (V : (Spec (CommRingCat.of R)).Opens)) :
    ∃ U : C.Opens, IsAffineOpen U ∧ U ≤ c ⁻¹ᵁ (V : (Spec (CommRingCat.of R)).Opens) ∧ ∀ x ∈ F, x
        ∈ U := by
  obtain ⟨π, hU, hV, over, -⟩ := 𝔉.exists_hom_proj_preimage_basicOpen_eq
  let A := MvPolynomial.homogeneousSubmodule (Fin 2) R
  let chart (i : Fin 2) := Proj.basicOpen A (MvPolynomial.X i)
  have full : iSup chart = ⊤ :=
    Proj.iSup_basicOpen_eq_top A MvPolynomial.X (irrelevant_le_span_X R 1)
  have affine (i : Fin 2) : IsAffineOpen (π ⁻¹ᵁ chart i) := by
    fin_cases i
    · change IsAffineOpen (π ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X 0))
      rw [hU]
      exact 𝔉.isAffineOpen_U
    · change IsAffineOpen (π ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X 1))
      rw [hV]
      exact 𝔉.isAffineOpen_V
  have : IsAffineHom π := by
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro y
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (full.ge (show y ∈ ⊤ from trivial))
    exact ⟨chart i, hi, Proj.isAffineOpen_basicOpen A _ (X_mem_one R 1 i) one_pos,
      affine i⟩
  let W := (ProjSpace.π R 1) ⁻¹ᵁ V.val
  have eq : π ⁻¹ᵁ W = c ⁻¹ᵁ V.val := by
    unfold W
    rw [← Scheme.Hom.comp_preimage, over]
  have inside : π.base '' (F : Set C) ⊆ (W : Set (Proj A)) := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ π ⁻¹ᵁ W
    rw [eq]
    exact hF x hx
  obtain ⟨f, n, pos, homogeneous, le, contains⟩ :=
    Proj.exists_basicOpen_le_and_subset A W _ (F.finite_toSet.image π.base) inside
  exact ⟨π ⁻¹ᵁ Proj.basicOpen A f, (Proj.isAffineOpen_basicOpen A f homogeneous pos).preimage π,
    (π.preimage_mono le).trans eq.le, fun x hx => contains ⟨x, hx, rfl⟩⟩

end AlgebraicGeometry.SmoothProperCurve
