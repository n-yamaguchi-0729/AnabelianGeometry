/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso

/-! # Cancelling the common rigidifying divisor in an Abel difference -/

public section

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} {I J B T L M N : X.Modules}

/-- Right cancellation using a chosen right inverse. -/
private theorem cancel_factor (e : N ⊗ I ≅ M ⊗ I) (h : I ⊗ J ≅ 𝟙_ X.Modules) : Nonempty (N ≅ M) :=
  ⟨(ρ_ N).symm ≪≫ whiskerLeftIso N h.symm ≪≫ (α_ N I J).symm ≪≫
    whiskerRightIso e J ≪≫ (α_ M I J) ≪≫ whiskerLeftIso M h ≪≫ ρ_ M⟩

/-- If the two point classes differ by the module M, the graph ideals
differ in the opposite order by that same module. -/
private theorem cancel_divisors (e : T ≅ M ⊗ L)
    (hT : J ⊗ T ≅ B) (hL : I ⊗ L ≅ B)
    (h : ∃ U : X.Modules, Nonempty (L ⊗ U ≅ 𝟙_ X.Modules)) :
    Nonempty (I ≅ M ⊗ J) := by
  obtain ⟨U, ⟨hu⟩⟩ := h
  exact cancel_factor (hL ≪≫ hT.symm ≪≫ whiskerLeftIso J e ≪≫ (α_ J M L).symm ≪≫
    whiskerRightIso (β_ J M) L) hu

/-- The basepoint factor and the duals of the point ideals cancel in
the difference of two Poincaré pullbacks. -/
theorem graph_ideal_ratio {A D E : X.IdealSheafData} (ha : A.IsInvertible)
    (hd : D.IsInvertible) (he : E.IsInvertible)
    (i : T ≅ D.invModule ⊗ E.module) (j : L ≅ A.invModule ⊗ E.module)
    (e : T ≅ M ⊗ L) : Nonempty (A.module ≅ M ⊗ D.module) := by
  obtain ⟨⟨a⟩, ⟨a'⟩⟩ := ha.nonempty_module_tensor_invModule_iso
  obtain ⟨d⟩ := hd.nonempty_module_tensor_invModule_iso.1
  obtain ⟨b⟩ := he.nonempty_module_tensor_invModule_iso.1
  refine cancel_divisors e (B := E.module)
    (whiskerLeftIso D.module i ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso d E.module ≪≫ λ_ E.module)
    (whiskerLeftIso A.module j ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso a E.module ≪≫ λ_ E.module) ?_
  let U := E.invModule ⊗ A.module
  refine ⟨U, ⟨whiskerRightIso j U ≪≫ (α_ _ _ _) ≪≫
    whiskerLeftIso A.invModule ?_ ≪≫ a'⟩⟩
  exact (α_ _ _ _).symm ≪≫ whiskerRightIso b A.module ≪≫ λ_ A.module

end AlgebraicGeometry.Scheme.Modules
