/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Nyll.SchemeTheory.Modules.OpenImmersionUnit
/-!
# Pullback isomorphisms from bijective sections

A map to the pushforward along an open immersion induces an isomorphism after pullback
when its components are bijective over opens contained in the image.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Sheaves.Proofs
namespace Scheme_Modules_nonempty_pullback_iso_of_bijective_app_of_le_opensRange

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
    AlgebraicGeometry.Scheme.Modules

theorem
  _root_.AlgebraicGeometry.Scheme.Modules.nonempty_pullback_iso_of_bijective_app_of_le_opensRange
    {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (M : Y.Modules) (L : X.Modules)
    (π : L ⟶ (Scheme.Modules.pushforward f).obj M)
    (hπ : ∀ U : X.Opens, U ≤ f.opensRange → Function.Bijective (π.app U)) :
    Nonempty ((Scheme.Modules.pullback f).obj L ≅ M) := by
  let adj := pullbackPushforwardAdjunction f
  let a : (Scheme.Modules.pullback f).obj L ⟶ M := (adj.homEquiv L M).symm π
  have ha : adj.unit.app L ≫ (pushforward f).map a = π :=
    (adj.unit_comp_map_eq_iff a π).mpr rfl
  have : IsIso a := Hom.isIso_iff_isIso_app.mpr fun U ↦ by
    let V := f ''ᵁ U
    have hv := f.image_le_opensRange U
    let hunit : IsIso ((adj.unit.app L).app V) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (Scheme.Modules.bijective_unit_app_of_le_opensRange f L V hv)
    let hπV : IsIso (π.app V) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hπ V hv)
    have happ : (adj.unit.app L).app V ≫ a.app (f ⁻¹ᵁ V) = π.app V := by
      exact (Hom.comp_app (adj.unit.app L) ((pushforward f).map a)).symm.trans
        (congrArg (fun k => k.app V) ha)
    have h : IsIso (a.app (f ⁻¹ᵁ V)) :=
      @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hunit hπV happ
    exact (f.preimage_image_eq U) ▸ h
  exact ⟨asIso a⟩

end Scheme_Modules_nonempty_pullback_iso_of_bijective_app_of_le_opensRange
end AlgebraicCurves.Geometry.Sheaves.Proofs
end ProofImplementation
