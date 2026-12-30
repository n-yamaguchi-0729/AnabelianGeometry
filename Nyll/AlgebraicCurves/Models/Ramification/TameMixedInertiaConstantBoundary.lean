/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
public import Nyll.AlgebraicCurves.Models.Ramification.OpenBoundary
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictEqMem
public import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality
public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-! # Restriction of geometric cusp places to arithmetic cusp places -/

public section

noncomputable section

open AlgebraicCurve AlgebraicGeometry CategoryTheory

namespace AlgebraicCurve.CurveModel

universe u v w

attribute [local instance] CurveModel.isIntegral

/-- The arithmetic restriction of a closed geometric place has centre the
image of its actual closed point. The local map is the original stalk map. -/
theorem restrictConstants_placeOfPoint_of_functionFieldMap
    {k κ : Type u} {F : Type v} {G : Type w} [Field k] [Field κ] [Field F] [Field G]
    [Algebra k κ] [Algebra k F] [Algebra k G] [Algebra κ G] [Algebra F G]
    [IsScalarTower k κ G] [IsScalarTower k F G] [Algebra.IsIntegral F G]
    (M : CurveModel k F) (N : CurveModel κ G)
    (d : N.C ⟶ M.C) (hd : DenseRange d)
    (hfield : ∀ a : F, N.ffEquiv (algebraMap F G a) = d.denseFieldMap hd (M.ffEquiv a))
    (y : closedPoints N.C) (hy : IsClosed ({d y.val} : Set M.C)) :
    (N.placeOfPoint y).restrictConstants F (K := k) = M.placeOfPoint ⟨d y.val, hy⟩ := by
  let x : closedPoints M.C := ⟨d y.val, hy⟩
  change ((N.placeOfPoint y).forgetConstants (K := k)).restrict F = M.placeOfPoint x
  apply (M.placeOfPoint x).restrict_eq_of_forall_mem
  intro z hz
  let a := (M.stalkValuationEquiv x).symm ⟨z, hz⟩
  have hza : M.ffEquiv z = algebraMap (M.C.presheaf.stalk x.val) M.C.functionField a := by
    have h := congrArg Subtype.val ((M.stalkValuationEquiv x).apply_symm_apply ⟨z, hz⟩)
    change ((M.stalkValuationEquiv x a : (M.placeOfPoint x).toValuationSubring) : F) = z at h
    rw [M.stalkValuationEquiv_coe] at h
    exact (M.ffEquiv.symm_apply_eq.mp h).symm
  have hlocal : N.ffEquiv (algebraMap F G z) =
      algebraMap (N.C.presheaf.stalk y.val) N.C.functionField (d.stalkMap y.val a) := by
    rw [hfield, hza]
    exact d.functionFieldMap_algebraMap_stalk hd y.val a
  have he : ((N.stalkValuationEquiv y (d.stalkMap y.val a) :
      (N.placeOfPoint y).toValuationSubring) : G) = algebraMap F G z := by
    rw [N.stalkValuationEquiv_coe, ← hlocal, N.ffEquiv.symm_apply_apply]
  change algebraMap F G z ∈ (N.placeOfPoint y).toValuationSubring
  rw [← he]
  exact (N.stalkValuationEquiv y (d.stalkMap y.val a)).property

/-- A geometric boundary place restricts to the original arithmetic
boundary under the actual coefficient pullback. -/
theorem restrictConstants_mem_openBoundaryPlaces
    {k κ : Type u} {F : Type v} {G : Type w} [Field k] [Field κ] [Field F] [Field G]
    [Algebra k κ] [Algebra k F] [Algebra k G] [Algebra κ G] [Algebra F G]
    [IsScalarTower k κ G] [IsScalarTower k F G] [Algebra.IsIntegral F G]
    (M : CurveModel k F) (N : CurveModel κ G)
    (d : N.C ⟶ M.C) [IsIntegralHom d] (hd : DenseRange d)
    (hfield : ∀ a : F, N.ffEquiv (algebraMap F G a) = d.denseFieldMap hd (M.ffEquiv a))
    {X Y : Scheme} (j : X ⟶ M.C) (i : Y ⟶ N.C)
    (hboundary : ∀ y : N.C, y ∉ Set.range i → d y ∉ Set.range j)
    (v : Place κ G) (hv : v ∈ N.openBoundaryPlaces i) :
    v.restrictConstants F (K := k) ∈ M.openBoundaryPlaces j := by
  let y := N.placeEquiv.symm v
  have hy : IsClosed ({d y.val} : Set M.C) := by
    simpa only [Set.image_singleton] using d.isClosedMap {y.val} y.property
  have hv' : N.placeOfPoint y = v := N.placeEquiv.apply_symm_apply v
  have hr := M.restrictConstants_placeOfPoint_of_functionFieldMap N d hd hfield y hy
  rw [hv', ← M.placeEquiv_apply] at hr
  change (M.placeEquiv.symm (v.restrictConstants F (K := k))).val ∉ Set.range j
  rw [hr, M.placeEquiv.symm_apply_apply]
  exact hboundary y.val hv

end AlgebraicCurve.CurveModel
