/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Projective.ModulesProjectiveSections
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.FinrankBaseChangeSectionsEqOne

/-! # Finite projective sections on two affine charts -/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

open scoped TensorProduct

private theorem chart_data {A : Type u} [CommRing A] {P : Type u} [AddCommGroup P]
    [Module A P] (line : Module.Invertible A P) :
    Module.Projective A P ∧ Module.Finite A P ∧
    (∀ (K : Type u) [Field K] [Algebra A K], Module.finrank K (K ⊗[A] P) = 1) :=
  ⟨inferInstance, inferInstance, fun K _ _ => Module.Invertible.finrank_eq_one K (K ⊗[A] P)⟩

end AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

open scoped TensorProduct

theorem sectionsOf_isInvertible_projective_finite_finrank
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    Module.Projective (𝒱.cover c).A0 (𝒱.sectionsOf c M).M0 ∧
    Module.Finite (𝒱.cover c).A0 (𝒱.sectionsOf c M).M0 ∧
    (∀ (K : Type u) [Field K] [Algebra (𝒱.cover c).A0 K],
      Module.finrank K (K ⊗[(𝒱.cover c).A0] (𝒱.sectionsOf c M).M0) = 1) ∧
    Module.Projective (𝒱.cover c).A1 (𝒱.sectionsOf c M).M1 ∧
    Module.Finite (𝒱.cover c).A1 (𝒱.sectionsOf c M).M1 ∧
    (∀ (K : Type u) [Field K] [Algebra (𝒱.cover c).A1 K],
      Module.finrank K (K ⊗[(𝒱.cover c).A1] (𝒱.sectionsOf c M).M1) = 1) ∧
    Module.Projective (𝒱.cover c).A01 (𝒱.sectionsOf c M).M01 ∧
    Module.Finite (𝒱.cover c).A01 (𝒱.sectionsOf c M).M01 ∧
    (∀ (K : Type u) [Field K] [Algebra (𝒱.cover c).A01 K],
      Module.finrank K (K ⊗[(𝒱.cover c).A01] (𝒱.sectionsOf c M).M01) = 1) := by
  obtain ⟨p, f, r⟩ := chart_data (invertible_affine_sections hM ⟨𝒱.U0, 𝒱.isAffineOpen_U0⟩)
  obtain ⟨q, g, s⟩ := chart_data (invertible_affine_sections hM ⟨𝒱.U1, 𝒱.isAffineOpen_U1⟩)
  exact ⟨p, f, r, q, g, s,
    chart_data (invertible_affine_sections hM ⟨𝒱.U0 ⊓ 𝒱.U1, 𝒱.isAffineOpen_inf⟩)⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
