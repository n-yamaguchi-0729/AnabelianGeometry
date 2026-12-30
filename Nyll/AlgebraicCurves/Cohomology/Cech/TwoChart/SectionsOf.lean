/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf

/-! # Evaluation of the native section presheaf on two charts -/

@[expose] public noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- Sections on an open as a module over the base ring. -/
abbrev moduleSectionsOfHom (c : X ⟶ Spec (.of R)) (M : X.Modules) (U : X.Opens) :
    Module R Γ(M, U) :=
  (Modules.toOModulePresheaf c M).module U

theorem isScalarTower_sections (c : X ⟶ Spec (.of R)) (M : X.Modules) (U : X.Opens) :
    let := algebraOfHom c U
    let := moduleSectionsOfHom c M U
    IsScalarTower R Γ(X, U) Γ(M, U) :=
  (Modules.toOModulePresheaf c M).isScalarTower U

/-- Restriction of sections as a linear map over the base ring. -/
def restrictSections (c : X ⟶ Spec (.of R)) (M : X.Modules) {U V : X.Opens} (h : V ≤ U) :
    let := moduleSectionsOfHom c M U
    let := moduleSectionsOfHom c M V
    Γ(M, U) →ₗ[R] Γ(M, V) :=
  Modules.sectionRestrictionOverBase c M h

variable (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec (.of R)) (M : X.Modules)

/-- The two-chart Čech data of the module. -/
def sectionsOf : TwoChartCech.Sections (𝒱.cover c) :=
  (Modules.toOModulePresheaf c M).twoChartSections 𝒱

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
