/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule

public import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafPullbackComap

/-! # Inverse images of ideal modules -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X X' : Scheme.{u}} (f : X' ⟶ X) (I : X.IdealSheafData)

private lemma vanishes_on_square {A B : Scheme.{u}} (i : A ⟶ X) (j : B ⟶ X') (g : B ⟶ A)
    (comm : j ≫ f = g ≫ i) (U : X.Opens) (x : Γ(X, U)) (hx : i.app U x = 0) :
    ((j ≫ f).app U).hom x = 0 := by
  have h : ((g ≫ i).app U).hom x = 0 := by
    change (g.app _).hom (i.app U x) = 0
    rw [hx, map_zero]
  rw [Scheme.Hom.congr_app comm U]
  change (B.presheaf.map _).hom (((g ≫ i).app U).hom x) = 0
  rw [h, map_zero]

lemma kernelι_unitToPushforwardUnit_map_eq_zero :
    (kernel.ι I.subschemeι.unitToPushforwardUnit ≫ f.unitToPushforwardUnit) ≫
      (SheafOfModules.pushforward f.toRingCatSheafHom).map
        (I.comap f).subschemeι.unitToPushforwardUnit = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext m
  apply vanishes_on_square f I.subschemeι (I.comap f).subschemeι _
    (Stacks.Divisors.comap_subschemeι_comm f I) U.unop
      ((kernel.ι I.subschemeι.unitToPushforwardUnit).val.app U m)
  exact congrArg (fun a => a.val.app U m) (kernel.condition I.subschemeι.unitToPushforwardUnit)

end AlgebraicGeometry.Scheme.IdealSheafData
