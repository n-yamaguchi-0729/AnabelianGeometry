/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ExteriorPower.PresheafExteriorPower
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal

/-! # Exterior sections and determinants

Apply the module reflector to the Stacks presheaf of exterior powers.
Its unit is a linear map on each open, natural in the input module.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Exterior power on presheaves of modules. -/
abbrev presheafExteriorPower (X : Scheme.{u}) (n : ℕ) :
    X.PresheafOfModules ⥤ X.PresheafOfModules :=
  _root_.PresheafOfModules.exteriorPowerFunctor X.sheaf.obj n

/-- Exterior power on sheaves of modules. -/
def sheafifiedExteriorPower (X : Scheme.{u}) (n : ℕ) : X.Modules ⥤ X.Modules :=
  (toPresheafOfModules X ⋙ presheafExteriorPower X n) ⋙ sheafify X

variable {X : Scheme.{u}}

/-- The determinant in the specified rank. -/
abbrev det (n : ℕ) (M : X.Modules) : X.Modules :=
  (sheafify X).obj (_root_.PresheafOfModules.extPow (O := X.sheaf.obj) n M.val)

@[simp] lemma exteriorPower_obj (n : ℕ) (M : X.Modules) :
    (sheafifiedExteriorPower X n).obj M =
      (_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        ((presheafExteriorPower X n).obj M.val) := rfl

/-- Exterior products of sections define sections of the exterior power sheaf. -/
def exteriorToSections (n : ℕ) (M : X.Modules) (U : X.Opens) :
    (⋀[Γ(X, U)]^n Γ(M, U)) →ₗ[Γ(X, U)] Γ(det n M, U) :=
  (((SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property).unit.app
    ((presheafExteriorPower X n).obj M.val)).app (op U)).hom

theorem exteriorToSections_naturality (n : ℕ) {M N : X.Modules} (φ : M ⟶ N)
    (U : X.Opens) (x : ⋀[Γ(X, U)]^n Γ(M, U)) :
    ((sheafifiedExteriorPower X n).map φ).app U (exteriorToSections n M U x) =
      exteriorToSections n N U
        (_root_.exteriorPower.map n (_root_.PresheafOfModules.ExteriorPower.appₗ φ.val
          (op U)) x) := by
  let A := SheafOfModules.sheafifyAdj X.sheaf.obj X.ringCatSheaf.property
  let g := (presheafExteriorPower X n).map φ.val
  exact congrArg (fun k => (_root_.PresheafOfModules.Hom.app k (op U)).hom
    (show ((presheafExteriorPower X n).obj M.val).obj (op U) from x))
      (A.unit.naturality g).symm

end AlgebraicGeometry.Scheme.Modules
