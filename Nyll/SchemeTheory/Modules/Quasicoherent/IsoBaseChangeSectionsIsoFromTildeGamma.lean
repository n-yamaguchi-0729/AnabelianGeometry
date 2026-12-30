/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildePullback
import StacksFrontier.AlgebraicGeometry.PullbackSections.Affine

/-!
Base change of module sections on affine schemes when the canonical tilde-to-module comparison
is an isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory
open scoped ChangeOfRings

namespace AlgebraicGeometry.Scheme.Modules

/-- The canonical map on sections over an affine base change is an isomorphism
when the source sheaf is associated to its module of global sections. -/
theorem isIso_baseChange_sections_of_isIso_fromTildeGamma
    {R S : CommRingCat.{u}} (φ : R ⟶ S) (M : (Spec R).Modules) (hM : IsIso M.fromTildeΓ) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv
        ((moduleSpecΓFunctor (R := R)).obj M)
        ((moduleSpecΓFunctor (R := S)).obj ((Scheme.Modules.pullback (Spec.map φ)).obj M))).symm
      ((moduleSpecΓFunctor (R := R)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app M) ≫
        (AlgebraicGeometry.pushforwardΓIso _ _ φ).hom.app ((Scheme.Modules.pullback (Spec.map
          φ)).obj M))) := by
  let : M.IsQuasicoherent := (AlgebraicGeometry.isQuasicoherent_iff_isIso_fromTildeΓ M).mpr hM
  let p := Spec.map φ
  let ΓR := moduleSpecΓFunctor (R := R)
  let ΓS := moduleSpecΓFunctor (R := S)
  let N := (Scheme.Modules.pullback p).obj M
  let unit := ΓR.map ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M) ≫
    (AlgebraicGeometry.pushforwardΓIso _ _ φ).hom.app N
  let adj := (ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv (ΓR.obj M) (ΓS.obj N)
  let e := quasicoherentPullbackSectionsIso R S φ M
  change IsIso (adj.symm unit)
  have he : adj.symm unit = e.hom := by
    apply adj.injective
    rw [Equiv.apply_symm_apply]
    ext m
    change unit m = e.hom ((1 : S) ⊗ₜ[R, φ.hom] m)
    exact (quasicoherentPullbackSectionsIso_hom_one_tmul R S φ M m).symm
  rw [he]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
