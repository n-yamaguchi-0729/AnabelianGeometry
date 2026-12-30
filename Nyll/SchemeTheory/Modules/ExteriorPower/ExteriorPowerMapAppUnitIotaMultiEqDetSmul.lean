/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Mathlib.LinearAlgebra.Determinant
import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ExteriorPowerDeterminants

/-! # Action of a matrix on a wedge of sections

An arbitrary tuple is the image of the standard basis under a linear
map. Transport the determinant identity on the free source through that
map, then apply the sheafification unit.
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

private theorem wedgeColumns {R E : Type u} [CommRing R] [AddCommGroup E] [Module R E]
    {n : ℕ} (a : Matrix (Fin n) (Fin n) R) (v : Fin n → E) :
    exteriorPower.ιMulti R n (fun j => ∑ i, a i j • v i) =
      a.det • exteriorPower.ιMulti R n v := by
  let b := Pi.basisFun R (Fin n)
  let L := b.constr R v
  have image : L ∘ b = v := funext (b.constr_basis R v)
  have cols : L ∘ (a.toLin b b ∘ b) = fun j => ∑ i, a i j • v i := by
    funext j
    simp only [Function.comp_apply, Matrix.toLin_self, map_sum, map_smul, L,
      Module.Basis.constr_basis]
  have eq := exteriorPower.iotaMulti_comp_eq_det_smul b (a.toLin b b) b
  rw [← LinearMap.det_toMatrix b, LinearMap.toMatrix_toLin] at eq
  rw [← cols, ← exteriorPower.map_apply_ιMulti, eq, map_smul, exteriorPower.map_apply_ιMulti,
    image]

theorem Scheme.Modules.exteriorToSections_columns {X : Scheme.{u}} (M : X.Modules)
    (U : X.Opens) {n : ℕ} (a : Matrix (Fin n) (Fin n) Γ(X, U)) (v : Fin n → Γ(M, U)) :
    Scheme.Modules.exteriorToSections n M U
      (exteriorPower.ιMulti Γ(X, U) n (fun j => ∑ i, a i j • v i)) =
    a.det • Scheme.Modules.exteriorToSections n M U (exteriorPower.ιMulti Γ(X, U) n v) := by
  rw [wedgeColumns]
  exact (Scheme.Modules.exteriorToSections n M U).map_smul _ _

theorem Scheme.Modules.exteriorPower_map_app_unit_iotaMulti_eq_det_smul
    {X : Scheme.{u}} {n : ℕ} {M N : X.Modules} (φ : M ⟶ N) {U : X.Opens}
    (e : Fin n → Γ(M, U)) (f : Fin n → Γ(N, U)) (a : Matrix (Fin n) (Fin n) Γ(X, U))
    (ha : ∀ j, φ.app U (e j) = ∑ i, a i j • f i) :
    ((Scheme.Modules.sheafifiedExteriorPower X n).map φ).app U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
            ((Scheme.Modules.presheafExteriorPower X n).obj M.val)).app (op U)
          (show ((Scheme.Modules.presheafExteriorPower X n).obj M.val).obj (op U) from
            exteriorPower.ιMulti (M := Γ(M, U)) Γ(X, U) n e)) =
      a.det • (show Γ(Scheme.Modules.det n N, U) from
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
            ((Scheme.Modules.presheafExteriorPower X n).obj N.val)).app (op U)
          (show ((Scheme.Modules.presheafExteriorPower X n).obj N.val).obj (op U) from
            exteriorPower.ιMulti (M := Γ(N, U)) Γ(X, U) n f))) := by
  refine (Scheme.Modules.exteriorToSections_naturality n φ U
    (exteriorPower.ιMulti Γ(X, U) n e)).trans ?_
  erw [exteriorPower.map_apply_ιMulti]
  have cols : PresheafOfModules.ExteriorPower.appₗ φ.val (op U) ∘ e =
      fun j => ∑ i, a i j • f i := funext ha
  rw [cols]
  exact Scheme.Modules.exteriorToSections_columns N U a f

end AlgebraicGeometry
