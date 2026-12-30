/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison

/-! # Kernel ideals, powers and duals under an isomorphism -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace Scheme_Hom_nonempty_pullback_ker_pow_invModule_iso_of_isIso
namespace AlgebraicGeometry.BCKerGlue

open Scheme.IdealSheafData

/-- Pulling back by an isomorphism is right adjoint to pulling back by its inverse. -/
theorem comap_eq_map_inv {X Y : Scheme.{u}} (f : Y ⟶ X) [IsIso f] (J : X.IdealSheafData) :
    J.comap f = J.map (inv f) := by
  apply le_antisymm
  · rw [le_map_iff_comap_le, ← comap_comp, IsIso.inv_hom_id, comap_id]
  · have bound := comap_mono f (comap_map_le J (inv f))
    dsimp only at bound
    rwa [← comap_comp, IsIso.hom_inv_id, comap_id] at bound

theorem ker_comap_eq_ker {X Y T : Scheme.{u}} (f : Y ⟶ X) [IsIso f] (p : T ⟶ X) (p' : T ⟶ Y)
    (hp : p' ≫ f = p) : p.ker.comap f = p'.ker := by
  have back : p ≫ inv f = p' := by rw [← hp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact (comap_eq_map_inv f p.ker).trans ((map_ker p (inv f)).trans (congrArg Scheme.Hom.ker back))

end AlgebraicGeometry.BCKerGlue

open AlgebraicGeometry.BCKerGlue in
theorem _root_.AlgebraicGeometry.Scheme.Hom.nonempty_pullback_ker_pow_invModule_iso_of_isIso
    {X Y T : Scheme.{u}} (f : Y ⟶ X) [IsIso f] (p : T ⟶ X) [IsClosedImmersion p] (p' : T ⟶ Y)
    (hp : p' ≫ f = p) (hI : p.ker.IsInvertible) (hI' : p'.ker.IsInvertible) (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback f).obj ((p.ker ^ n).invModule) ≅ ((p'.ker) ^ n).invModule) ∧
      Nonempty ((Scheme.Modules.pullback f).obj ((p.ker ^ n).module) ≅ ((p'.ker) ^ n).module) := by
  have eq : p'.ker ^ n = (p.ker ^ n).comap f := by
    rw [Stacks.IdealSheaf.comap_pow, ker_comap_eq_ker f p p' hp]
  have line := hI.pow n
  have pulled := hI'.pow n
  rw [eq] at pulled ⊢
  have cmp := line.isIso_pullbackModuleComparison f pulled
  exact ⟨line.pullback_inverse_of_comparison f, ⟨@asIso _ _ _ _ _ cmp⟩⟩

end Scheme_Hom_nonempty_pullback_ker_pow_invModule_iso_of_isIso
end AlgebraicCurves.Geometry.Schemes.Proofs
