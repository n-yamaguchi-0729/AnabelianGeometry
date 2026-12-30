/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor

/-! # Pullback of regular functions as sections of the tensor unit -/

@[expose] public section

open CategoryTheory Opposite MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (φ : X ⟶ Y)

private theorem unit_adjunct :
    (pullbackPushforwardAdjunction φ).homEquiv _ _ (pullbackUnitIso φ).hom =
      SheafOfModules.unitToPushforwardObjUnit φ.toRingCatSheafHom :=
  Equiv.apply_symm_apply ((pullbackPushforwardAdjunction φ).homEquiv _ _) _

theorem pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection
    (U : Y.Opens) (g : Γ(Y, U)) :
    (pullbackUnitIso φ).hom.app (φ ⁻¹ᵁ U) (pullbackLocalSection φ (toUnitSection U g)) =
      toUnitSection (φ ⁻¹ᵁ U) (φ.app U g) := by
  erw [app_pullbackLocalSection, unit_adjunct]
  rfl

theorem pullbackUnitIso_inv_app_image (U : Y.Opens) (g : Γ(Y, U)) :
    (pullbackUnitIso φ).inv.app (φ ⁻¹ᵁ U) (toUnitSection (φ ⁻¹ᵁ U) (φ.app U g)) =
      pullbackLocalSection φ (toUnitSection U g) := by
  rw [← pullbackUnitIso_hom_app_pullbackLocalSection_toUnitSection]
  exact congrArg (fun k => Hom.app k (φ ⁻¹ᵁ U) (pullbackLocalSection φ (toUnitSection U g)))
    (pullbackUnitIso φ).hom_inv_id

end AlgebraicGeometry.Scheme.Modules
