/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Properties
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.FibreStalk

/-! # Local rings of fibres -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- The stalk quotient at a point of a locally quasi-finite morphism has dimension zero. -/
theorem LocallyQuasiFinite.ringKrullDim_stalk_quotient_eq_zero
    {X Y : Scheme.{u}} (g : X ⟶ Y) [LocallyQuasiFinite g] (x : X) :
    ringKrullDim ((X.presheaf.stalk x) ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (g.base x))).map (g.stalkMap x).hom) = 0 := by
  have hmax : IsMax (g.asFiber x) := by
    intro y hy
    change y ⤳ g.asFiber x at hy
    exact hy.eq.le
  rw [ringKrullDim_eq_of_ringEquiv (quotientStalkEquivFiberStalk g x),
    ringKrullDim_stalk_eq_coheight, Order.coheight_eq_zero.mpr hmax]; rfl

/-- A fibre is reduced exactly when the source local rings over that point are reduced after
quotienting by the extended maximal ideal of the target local ring. -/
theorem Scheme.Hom.isReduced_fiber_iff_quotient_stalk {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) :
    IsReduced (f.fiber y) ↔ ∀ x : X, f x = y →
      _root_.IsReduced ((X.presheaf.stalk x) ⧸
        Ideal.map (f.stalkMap x).hom (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x)))) := by
  constructor
  · intro hf x hx
    subst y
    have : IsReduced (f.fiber (f x)) := hf
    let e := quotientStalkEquivFiberStalk f x
    exact isReduced_of_injective e e.injective
  · intro h
    have atPoint (x : X) (hx : f x = y) (w : f.fiber y) (hw : f.fiberι y w = x) :
        _root_.IsReduced ((f.fiber y).presheaf.stalk w) := by
      subst y
      have heq : w = f.asFiber x := (f.fiberι (f x)).isEmbedding.injective
        (hw.trans (f.fiberι_asFiber x).symm)
      rw [heq]
      have := h x rfl
      let e := quotientStalkEquivFiberStalk f x
      exact isReduced_of_injective e.symm e.symm.injective
    have : ∀ w : f.fiber y, _root_.IsReduced ((f.fiber y).presheaf.stalk w) := fun w =>
      atPoint (f.fiberι y w) (f.fiberHomeo y w).property w rfl
    exact isReduced_of_isReduced_stalk (f.fiber y)

/-- The closed fibre over a local ring is reduced when the quotients of the source stalks by
the extended maximal ideal are reduced. -/
theorem isReduced_pullback_residue_of_forall_isReduced_stalk_quotient
    {A : Type u} [CommRing A] [IsLocalRing A]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (CommRingCat.of A))
    (h : ∀ x : X, toBase.base x = IsLocalRing.closedPoint A →
      _root_.IsReduced (X.presheaf.stalk x ⧸
        Ideal.map ((X.presheaf.germ ⊤ x trivial).hom.comp
          (toBase.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom))
          (IsLocalRing.maximalIdeal A))) :
    IsReduced (pullback toBase (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))) := by
  let R : CommRingCat.{u} := .of A
  let Y := Spec R
  let y : Y := IsLocalRing.closedPoint A
  let i : Y.presheaf.stalk y ≅ R := stalkClosedPointIso R
  have hGerm : (Scheme.ΓSpecIso R).inv ≫ Y.presheaf.germ ⊤ y trivial = i.inv := by
    rw [← ΓSpecIso_hom_stalkClosedPointIso_inv, Iso.inv_hom_id_assoc]
  have : IsReduced (toBase.fiber y) := by
    apply (toBase.isReduced_fiber_iff_quotient_stalk y).mpr
    intro x hx
    have hMax : Ideal.map ((Scheme.ΓSpecIso R).inv ≫ Y.presheaf.germ ⊤ (toBase x) trivial).hom
        (IsLocalRing.maximalIdeal A) = IsLocalRing.maximalIdeal (Y.presheaf.stalk (toBase x)) := by
      rw [hx, hGerm]
      exact IsLocalRing.map_ringEquiv_maximalIdeal i.symm.commRingCatIsoToRingEquiv
    have hStalk : Y.presheaf.germ ⊤ (toBase x) trivial ≫ toBase.stalkMap x =
        toBase.appTop ≫ X.presheaf.germ ⊤ x trivial := toBase.germ_stalkMap ⊤ x trivial
    rw [← hMax, Ideal.map_map, ← CommRingCat.hom_comp, Category.assoc, hStalk,
      ← Category.assoc, CommRingCat.hom_comp, CommRingCat.hom_comp]
    exact h x hx
  let e := (IsLocalRing.ResidueField.mapEquiv i.commRingCatIsoToRingEquiv).toCommRingCatIso
  let g := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  have hRes : Y.residue y ≫ e.hom = i.hom ≫ CommRingCat.ofHom (IsLocalRing.residue A) := rfl
  have hMap : Spec.map e.hom ≫ Y.fromSpecResidueField y = g := by
    change Spec.map e.hom ≫ Y.fromSpecResidueField y =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
    erw [Scheme.fromSpecResidueField, ← Spec.map_comp_assoc, hRes, ← Spec_stalkClosedPointIso R,
      ← Spec.map_comp, Iso.inv_hom_id_assoc]
  let j : pullback toBase g ⟶ toBase.fiber y :=
    pullback.map toBase g toBase (Y.fromSpecResidueField y) (𝟙 _) (Spec.map e.hom) (𝟙 _)
      (by erw [Category.comp_id]) (by erw [Category.comp_id, hMap])
  have : IsIso e.hom := e.isIso_hom
  have he : IsIso (Spec.map e.hom) := inferInstance
  have : IsIso j := by
    unfold j
    exact @pullback.map_isIso _ _ _ _ _ _ _ _ toBase g _ toBase _ _ (𝟙 _) (Spec.map e.hom)
      (𝟙 _) _ _ (by infer_instance) he (by infer_instance)
  exact isReduced_of_isOpenImmersion j

end AlgebraicGeometry
