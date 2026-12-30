/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.ArithmeticBoundaryEtale
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafResolution

/-!
# Descent of effective Cartier ideals through open immersions

An affine neighbourhood in the source has an actual affine open image, with
isomorphic section rings. Thus a principal regular generator transports to
that image. This supplies the local descent used by the Rees-chart cover.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}}

/-- A regular principal generator on an open source neighbourhood gives
one on its actual affine open image. -/
theorem isEffectiveCartierAt_of_comap_openImmersion
    (I : X.IdealSheafData) (j : Y ⟶ X) [IsOpenImmersion j] (y : Y)
    (h : (I.comap j).IsEffectiveCartierAt y) : I.IsEffectiveCartierAt (j y) := by
  obtain ⟨V, hy, a, ha, hI⟩ := h
  let U : X.affineOpens := ⟨j ''ᵁ V.val, V.property.image_of_isOpenImmersion j⟩
  let e : Γ(X, U.val) ≅ Γ(Y, V.val) := j.appIso V.val
  let b : Γ(X, U.val) := e.inv.hom a
  have he : Function.Injective e.hom.hom :=
    (ConcreteCategory.bijective_of_isIso e.hom).injective
  have hb : e.hom.hom b = a := by
    change (e.inv ≫ e.hom).hom a = a
    rw [e.inv_hom_id]
    rfl
  refine ⟨U, ⟨y, hy, rfl⟩, b, ?_, ?_⟩
  · apply (Commute.isRegular_iff (Commute.all b)).mpr
    intro s t hst
    apply he
    apply ha.left
    have heq := congrArg e.hom.hom hst
    simpa only [map_mul, hb] using heq
  · have hm : (I.ideal U).map e.hom.hom = Ideal.span {a} := by
      rw [Scheme.Hom.appIso_hom']
      rw [← ideal_comap_of_isAffineOpen I j U V (j.preimage_image_eq V.val).ge]
      exact hI
    have hi : e.inv.hom.comp e.hom.hom = RingHom.id Γ(X, U.val) := by
      change (e.hom ≫ e.inv).hom = _
      rw [e.hom_inv_id]
      rfl
    have hm' := congrArg (fun J : Ideal Γ(Y, V.val) => J.map e.inv.hom) hm
    rw [Ideal.map_map, hi, Ideal.map_id, Ideal.map_span, Set.image_singleton] at hm'
    exact hm'

end AlgebraicGeometry.Scheme.IdealSheafData
