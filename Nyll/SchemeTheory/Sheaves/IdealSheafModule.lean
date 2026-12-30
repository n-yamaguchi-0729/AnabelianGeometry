/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import StacksFrontier.AlgebraicGeometry.ClosedImmersion.IdealSheafKer

/-!
# The native module of an ideal sheaf

The ideal module is the actual kernel of the quotient structure-sheaf map.
These general scheme constructions are shared with the Cartier-divisor consumers.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The canonical map from the structure module to the pushforward structure module. -/
abbrev Scheme.Hom.unitToPushforwardUnit (f : X ⟶ Y) :
    SheafOfModules.unit Y.ringCatSheaf ⟶
      (SheafOfModules.pushforward f.toRingCatSheafHom).obj (SheafOfModules.unit X.ringCatSheaf) :=
  RingedSpaceModuleAdjunction.structureSheafModuleHom f.toLRSHom.toShHom

/-- The structure-module map to an empty source is zero. -/
theorem Scheme.Hom.unitToPushforwardUnit_eq_zero_of_isEmpty (f : X ⟶ Y) [IsEmpty X] :
    f.unitToPushforwardUnit = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext
  have h : f ⁻¹ᵁ U.unop = ⊥ := by
    ext x
    exact (IsEmpty.false x).elim
  have : Subsingleton Γ(X, f ⁻¹ᵁ U.unop) := h ▸ inferInstanceAs (Subsingleton Γ(X, ⊥))
  exact Subsingleton.elim (α := Γ(X, f ⁻¹ᵁ U.unop)) _ _

namespace Scheme.IdealSheafData

/-- The ideal module, realized as the kernel of the quotient structure-sheaf map. -/
def module (I : X.IdealSheafData) : X.Modules :=
  Stacks.ClosedImmersion.idealSheaf I.subschemeι.toLRSHom.toShHom

/-- The inclusion of the ideal module into the structure module. -/
def moduleι (I : X.IdealSheafData) : I.module ⟶ 𝟙_ X.Modules :=
  Stacks.ClosedImmersion.idealSheafι I.subschemeι.toLRSHom.toShHom

/-- On an affine open, the inclusion of the ideal module is injective with range the
corresponding ideal of ring sections. -/
theorem range_moduleIota_app_and_injective {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) :
    Set.range (I.moduleι.app U) = (I.ideal U : Set Γ(X, U)) ∧
      Function.Injective (I.moduleι.app U) := by
  exact ⟨congrArg SetLike.coe (Stacks.ClosedImmersion.range_idealSheafι_val_app_subschemeι I U),
    Stacks.ClosedImmersion.injective_idealSheafι_val_app I.subschemeι.toLRSHom.toShHom U.val⟩

/-- The dual of the ideal module. -/
def invModule (I : X.IdealSheafData) : X.Modules :=
  Scheme.Modules.tensorDual I.module

/-- The module of the unit ideal is canonically the structure module. -/
def topModuleIso : (⊤ : X.IdealSheafData).module ≅ 𝟙_ X.Modules :=
  (kernelIsoOfEq (⊤ : X.IdealSheafData).subschemeι.unitToPushforwardUnit_eq_zero_of_isEmpty ≪≫
    kernelZeroIsoSource : (kernel ((⊤ : X.IdealSheafData).subschemeι.unitToPushforwardUnit) :
      SheafOfModules X.ringCatSheaf) ≅ SheafOfModules.unit X.ringCatSheaf)

/-- The dual of the unit ideal module is canonically the structure module. -/
def topInvModuleIso : (⊤ : X.IdealSheafData).invModule ≅ 𝟙_ X.Modules :=
  Scheme.Modules.dualMapIso topModuleIso ≪≫ MonoidalClosed.unitIsoSelf (𝟙_ X.Modules)

end Scheme.IdealSheafData

end AlgebraicGeometry

end
