/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Util.WithWeakNamespace
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

/-!
# Unit-module and structure-sheaf Čech groups

For a two-affine-open cover, sections of the unit module and structure-sheaf sections give
canonically equivalent zeroth and first Čech groups.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_TwoAffineOpenCover_exists_sectionsOf_unit_equiv_structureSheafSections

noncomputable section

universe u

open _root_.CategoryTheory
open _root_.AlgebraicGeometry
open _root_.Opposite

namespace AlgebraicGeometry
open _root_.AlgebraicGeometry
namespace Scheme
open _root_.AlgebraicGeometry.Scheme
namespace TwoAffineOpenCover
open _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover
open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry
namespace UnitComparison

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R))

/-- Čech sections of the unit module for the two-affine-open cover. -/
abbrev SU : TwoChartCech.Sections (𝒱.cover c) :=
  𝒱.sectionsOf c (SheafOfModules.unit X.ringCatSheaf : X.Modules)
/-- Structure-sheaf Čech sections for the same cover. -/
abbrev SO : TwoChartCech.Sections (𝒱.cover c) := 𝒱.structureSheafSections c

theorem cechDiff_eq (s : (SU 𝒱 c).M0 × (SU 𝒱 c).M1) :
    (show (SO 𝒱 c).M01 from (SU 𝒱 c).cechDiff s)
      = (SO 𝒱 c).cechDiff (show (SO 𝒱 c).M0 × (SO 𝒱 c).M1 from s) := by
  rw [TwoChartCech.Sections.cechDiff_apply, TwoChartCech.Sections.cechDiff_apply]
  exact congrArg₂ (· - ·) (one_mul ((𝒱.cover c).ρ1 s.2)).symm rfl

/-- The canonical linear equivalence between the two zeroth Čech groups. -/
def equivH0 : (SU 𝒱 c).H0 ≃ₗ[R] (SO 𝒱 c).H0 :=
  LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (LinearMap.ext (cechDiff_eq 𝒱 c)))

/-- Regard a compatible pair of unit-module sections as structure-sheaf sections. -/
def toFunH0 (x : (SU 𝒱 c).H0) : (SO 𝒱 c).H0 :=
  equivH0 𝒱 c x

/-- Regard a compatible pair of structure-sheaf sections as unit-module sections. -/
def invFunH0 (x : (SO 𝒱 c).H0) : (SU 𝒱 c).H0 :=
  (equivH0 𝒱 c).symm x

theorem range_eq :
    (show Submodule R (SO 𝒱 c).M01 from LinearMap.range (SU 𝒱 c).cechDiff)
      = LinearMap.range (SO 𝒱 c).cechDiff :=
  congrArg LinearMap.range (LinearMap.ext (cechDiff_eq 𝒱 c))

/-- The canonical linear equivalence between the two first Čech groups. -/
def equivH1 : (SU 𝒱 c).H1 ≃ₗ[R] (SO 𝒱 c).H1 :=
  Submodule.quotEquivOfEq _ _ (range_eq 𝒱 c)

end UnitComparison

end AlgebraicGeometry.Scheme.TwoAffineOpenCover

with_weak_namespace AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover TwoAffineOpenCover in
with_weak_namespace _root_.AlgebraicGeometry.Scheme.TwoAffineOpenCover
theorem exists_sectionsOf_unit_equiv_structureSheafSections
    {R : Type u} [CommRing R] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R)) :
    ∃ (e0 : (𝒱.sectionsOf c (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H0 ≃ₗ[R]
          (𝒱.structureSheafSections c).H0)
      (e1 : (𝒱.sectionsOf c (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H1 ≃ₗ[R]
          (𝒱.structureSheafSections c).H1),
      (∀ x, ((e0 x : (𝒱.structureSheafSections c).M0 × (𝒱.structureSheafSections c).M1)) = x.val) ∧
      (∀ y : (𝒱.sectionsOf c (SheafOfModules.unit X.ringCatSheaf : X.Modules)).M01,
          e1 (Submodule.Quotient.mk y)
            = Submodule.Quotient.mk (show (𝒱.structureSheafSections c).M01 from y)) := by
  refine ⟨UnitComparison.equivH0 𝒱 c, UnitComparison.equivH1 𝒱 c, ?_, ?_⟩
  · exact LinearEquiv.coe_ofEq_apply _
  · exact Submodule.quotEquivOfEq_mk _ _ (UnitComparison.range_eq 𝒱 c)

end
end Scheme_TwoAffineOpenCover_exists_sectionsOf_unit_equiv_structureSheafSections
end AlgebraicCurves.Geometry.Schemes.Proofs
end ProofImplementation
