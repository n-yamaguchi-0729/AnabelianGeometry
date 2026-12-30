/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import Mathlib.Util.WithWeakNamespace
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange

/-! # Restriction to the intersection of two affine charts

Apply the Stacks restriction equivalence to the two inclusions of the
affine intersection. Local triviality supplies quasi-coherence.
-/

@[expose] public section

universe u

open CategoryTheory TensorProduct
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange
  (baseChangeEquiv baseChangeEquiv_one_tmul)

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem exists_sectionsOf_overlap_linearEquiv_baseChange_of_isInvertible
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) :
    let : Algebra (𝒱.cover c).A0 (𝒱.cover c).A01 := (𝒱.cover c).ρ0.toRingHom.toAlgebra
    let : Algebra (𝒱.cover c).A1 (𝒱.cover c).A01 := (𝒱.cover c).ρ1.toRingHom.toAlgebra
    ∃ (rbc0 : (𝒱.cover c).A01 ⊗[(𝒱.cover c).A0] (𝒱.sectionsOf c M).M0 ≃ₗ[(𝒱.cover c).A01]
                (𝒱.sectionsOf c M).M01)
      (rbc1 : (𝒱.cover c).A01 ⊗[(𝒱.cover c).A1] (𝒱.sectionsOf c M).M1 ≃ₗ[(𝒱.cover c).A01]
                (𝒱.sectionsOf c M).M01),
      (∀ m, rbc0 ((1 : (𝒱.cover c).A01) ⊗ₜ[(𝒱.cover c).A0] m) = (𝒱.sectionsOf c M).r0 m) ∧
      (∀ m, rbc1 ((1 : (𝒱.cover c).A01) ⊗ₜ[(𝒱.cover c).A1] m) = (𝒱.sectionsOf c M).r1 m) := by
  have : M.IsQuasicoherent := M.isQuasicoherent_of_locallyTrivial hM.exists_trivialization
  exact ⟨baseChangeEquiv M 𝒱.isAffineOpen_inf 𝒱.isAffineOpen_U0 inf_le_left,
    baseChangeEquiv M 𝒱.isAffineOpen_inf 𝒱.isAffineOpen_U1 inf_le_right,
    baseChangeEquiv_one_tmul M 𝒱.isAffineOpen_inf 𝒱.isAffineOpen_U0 inf_le_left,
    baseChangeEquiv_one_tmul M 𝒱.isAffineOpen_inf 𝒱.isAffineOpen_U1 inf_le_right⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
