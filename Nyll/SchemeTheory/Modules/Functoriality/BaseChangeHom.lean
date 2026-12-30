/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Mates
public import StacksFrontier.AlgebraicGeometry.Modules.PullbackCanonical
public import StacksFrontier.AlgebraicGeometry.PushforwardRegularity.OpenBaseChange

/-!
# Base-change morphisms for module sheaves

The Stacks direct-image comparison of the square determines the base-change
morphism and its equivalent inverse-image comparison by adjunction.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

open Stacks.AlgebraicGeometry.AffinePushforward (pushforwardSquareIso baseChangeNatTrans)

/-- Maps out of a pulled-back module sheaf are determined by their composites with
the adjunction unit on each open of the base. -/
theorem pullback_hom_ext_of_unit_app {T T' : Scheme.{u}} (ψ : T' ⟶ T)
    {M : T.Modules} {N : T'.Modules} (f₁ f₂ : (pullback ψ).obj M ⟶ N)
    (h : ∀ U : T.Opens, ((pullbackPushforwardAdjunction ψ).unit.app M).app U ≫
      f₁.app (ψ ⁻¹ᵁ U) = ((pullbackPushforwardAdjunction ψ).unit.app M).app U ≫
        f₂.app (ψ ⁻¹ᵁ U)) : f₁ = f₂ := by
  refine ((pullbackPushforwardAdjunction ψ).homEquiv M N).injective
    (Scheme.Modules.hom_ext _ _ fun U => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.Hom.comp_app]
  exact h U

variable {X T X' T' : Scheme.{u}} {π : X ⟶ T} {ψ : T' ⟶ T} {π' : X' ⟶ T'} {g' : X' ⟶ X}

/-- The comparison of the composite inverse images is the inverse conjugate
of the direct-image comparison. -/
def pullbackTwoSquare (h : g' ≫ π = π' ≫ ψ) :
    TwoSquare (pullback ψ) (pullback π) (pullback π') (pullback g') :=
  (conjugateEquiv ((pullbackPushforwardAdjunction π).comp (pullbackPushforwardAdjunction g'))
    ((pullbackPushforwardAdjunction ψ).comp (pullbackPushforwardAdjunction π'))).symm
    (pushforwardSquareIso h).hom

instance isIso_pullbackTwoSquare (h : g' ≫ π = π' ≫ ψ) :
    IsIso (pullbackTwoSquare h) := by
  unfold pullbackTwoSquare
  infer_instance

private theorem mate_pullbackTwoSquare (h : g' ≫ π = π' ≫ ψ) :
    mateEquiv (pullbackPushforwardAdjunction π) (pullbackPushforwardAdjunction π')
        (pullbackTwoSquare h) = baseChangeNatTrans h := by
  apply (mateEquiv (pullbackPushforwardAdjunction g') (pullbackPushforwardAdjunction ψ)).injective
  rw [iterated_mateEquiv_conjugateEquiv,
    Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans_eq, Equiv.apply_symm_apply]
  exact Equiv.apply_symm_apply _ _

theorem baseChangeHom_counit (h : g' ≫ π = π' ≫ ψ) (F : X.Modules) :
    (pullback π').map ((baseChangeNatTrans h).app F) ≫
        (pullbackPushforwardAdjunction π').counit.app ((pullback g').obj F) =
      (pullbackTwoSquare h).app ((pushforward π).obj F) ≫
        (pullback g').map ((pullbackPushforwardAdjunction π).counit.app F) := by
  rw [← mate_pullbackTwoSquare]
  exact mateEquiv_counit (pullbackPushforwardAdjunction π)
    (pullbackPushforwardAdjunction π') (pullbackTwoSquare h) F

theorem unit_baseChangeHom (h : g' ≫ π = π' ≫ ψ) (M : T.Modules) :
    (pullback ψ).map ((pullbackPushforwardAdjunction π).unit.app M) ≫ (baseChangeNatTrans h).app
      ((pullback
        π).obj M) =
      (pullbackPushforwardAdjunction π').unit.app ((pullback ψ).obj M) ≫
        (pushforward π').map ((pullbackTwoSquare h).app M) := by
  rw [← mate_pullbackTwoSquare]
  exact unit_mateEquiv (pullbackPushforwardAdjunction π)
    (pullbackPushforwardAdjunction π') (pullbackTwoSquare h) M

/-- Transport between equal morphisms on inverse images conjugates to the inverse
transport on direct images. -/
theorem conjugateEquiv_pullbackCongr_hom {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (e : f = g) :
    conjugateEquiv (pullbackPushforwardAdjunction g) (pullbackPushforwardAdjunction f)
        (pullbackCongr e).hom =
      (pushforwardCongr e).inv := by
  cases e
  rw [show (pullbackCongr (rfl : f = f)).hom = 𝟙 _ from rfl, conjugateEquiv_id]
  refine NatTrans.ext (funext fun M => Scheme.Modules.hom_ext _ _ fun U => ?_)
  simp only [NatTrans.id_app, Scheme.Modules.Hom.id_app, pushforwardCongr_inv_app_app,
    eqToHom_refl, op_id]
  exact (M.presheaf.map_id _).symm

variable (π ψ π' g')

theorem conjugateEquiv_pullbackTwoSquare (h : g' ≫ π = π' ≫ ψ) :
    conjugateEquiv ((pullbackPushforwardAdjunction π).comp (pullbackPushforwardAdjunction g'))
        ((pullbackPushforwardAdjunction ψ).comp (pullbackPushforwardAdjunction π'))
        (pullbackTwoSquare h) =
      (pushforwardComp g' π).hom ≫ (pushforwardCongr h).hom ≫ (pushforwardComp π' ψ).inv :=
  Equiv.apply_symm_apply _ _


theorem pullbackPushforwardAdjunction_homEquiv_baseChangeHom (h : g' ≫ π = π' ≫ ψ) (F : X.Modules) :
    (pullbackPushforwardAdjunction ψ).homEquiv _ _ ((baseChangeNatTrans h).app F) =
      (pushforward π).map ((pullbackPushforwardAdjunction g').unit.app F) ≫
        (pushforwardComp g' π).hom.app _ ≫ (pushforwardCongr h).hom.app _ ≫ (pushforwardComp π'
            ψ).inv.app _ := by
  rw [Adjunction.homEquiv_unit,
    Stacks.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans_eq]
  simpa only [pushforwardSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc, Functor.id_obj,
      Functor.comp_obj] using (unit_mateEquiv_symm (pullbackPushforwardAdjunction g')
      (pullbackPushforwardAdjunction ψ) (pushforwardSquareIso h).hom F).symm

theorem unit_app_app_comp_baseChangeHom_app (h : g' ≫ π = π' ≫ ψ) (F : X.Modules) (U : T.Opens) :
    ((pullbackPushforwardAdjunction ψ).unit.app ((pushforward π).obj F)).app U ≫
        ((baseChangeNatTrans h).app F).app (ψ ⁻¹ᵁ U) =
      ((pullbackPushforwardAdjunction g').unit.app F).app (π ⁻¹ᵁ U) ≫
        ((pullback g').obj F).presheaf.map
          (eqToHom (show (π' ≫ ψ) ⁻¹ᵁ U = (g' ≫ π) ⁻¹ᵁ U by rw [h])).op := by
  have sectionEquality := congrArg (fun t => Scheme.Modules.Hom.app t U)
    (pullbackPushforwardAdjunction_homEquiv_baseChangeHom π ψ π' g' h F)
  simp only [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app] at sectionEquality
  exact sectionEquality

end AlgebraicGeometry.Scheme.Modules
