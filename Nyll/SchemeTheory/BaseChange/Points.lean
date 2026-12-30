/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Nyll.SchemeTheory.BaseChange.SchemeHomOver
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Points of a base change via the slice adjunction

Composition with a base map is left adjoint to pullback. Both directions
of the point correspondence and their naturality follow from this adjunction.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- Underlying object of the inverse image. -/
abbrev baseChangeScheme (f : A ⟶ Spec (CommRingCat.of R)) : Scheme.{u} :=
  ((Over.pullback ι).obj (Over.mk f)).left

/-- Projection to the new base. -/
abbrev baseChangeStr (f : A ⟶ Spec (CommRingCat.of R)) :
    baseChangeScheme ι f ⟶ Spec (CommRingCat.of R') :=
  ((Over.pullback ι).obj (Over.mk f)).hom

/-- Keep the given computational maps while using the adjunction for the inverse laws. -/
def withMaps {P Q : Type*} (e : P ≃ Q) (a : P → Q) (b : Q → P)
    (ha : ∀ x, e x = a x) (hb : ∀ y, e.symm y = b y) : P ≃ Q where
  toFun := a
  invFun := b
  left_inv x := by rw [← ha, ← hb, Equiv.symm_apply_apply]
  right_inv y := by rw [← hb, ← ha, Equiv.apply_symm_apply]

/-- The slice adjunction on points over any base scheme. -/
def pullbackPoints {S Y X T : Scheme.{u}} (g : Y ⟶ S) (p : X ⟶ S) (t : T ⟶ Y) :
    SchemeHomOver t (pullback.snd p g) ≃ SchemeHomOver (t ≫ g) p :=
  withMaps ((triangleEquiv t (pullback.snd p g)).trans
    (((Over.mapPullbackAdj g).homEquiv (Over.mk t) (Over.mk p)).symm.trans
      (triangleEquiv (t ≫ g) p).symm))
    (fun x => ⟨x.val ≫ pullback.fst p g, (Category.assoc _ _ _).trans
      ((congrArg (x.val ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) x.property)))⟩)
    (fun y => ⟨pullback.lift y.val t y.property, pullback.lift_snd _ _ _⟩)
    (by
      intro x
      simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
      rfl)
    (by
      intro y
      simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv]
      rfl)

/-- Transpose a point using the map-pullback adjunction. -/
def baseChangePointEquiv {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R')) :
    SchemeHomOver t' (baseChangeStr ι f) ≃ SchemeHomOver (t' ≫ ι) f :=
  pullbackPoints ι f t'

/-- Forget the new base by transposition. -/
def baseChangePointToBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (x : SchemeHomOver t' (baseChangeStr ι f)) : SchemeHomOver (t' ≫ ι) f :=
  baseChangePointEquiv ι t' x

/-- Recover the unique point above a compatible point. -/
def baseChangePointOfBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (y : SchemeHomOver (t' ≫ ι) f) : SchemeHomOver t' (baseChangeStr ι f) :=
  (baseChangePointEquiv ι t').symm y

@[simp]
theorem baseChangePointToBase_coe {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (x : SchemeHomOver t' (baseChangeStr ι f)) :
    (baseChangePointToBase ι x).val = x.val ≫ pullback.fst f ι :=
  rfl

@[simp]
theorem baseChangePointOfBase_coe {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (y : SchemeHomOver (t' ≫ ι) f) :
    (baseChangePointOfBase ι y).val = pullback.lift y.val t' y.property :=
  rfl

@[simp]
theorem baseChangePointToBase_ofBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (y : SchemeHomOver (t' ≫ ι) f) :
    baseChangePointToBase ι (baseChangePointOfBase ι y) = y :=
  (baseChangePointEquiv ι t').apply_symm_apply y

@[simp]
theorem baseChangePointOfBase_toBase {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (x : SchemeHomOver t' (baseChangeStr ι f)) :
    baseChangePointOfBase ι (baseChangePointToBase ι x) = x :=
  (baseChangePointEquiv ι t').symm_apply_apply x

theorem baseChangePointToBase_schemeHomOverComp {T T' : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R')) (t' : T' ⟶ Spec (CommRingCat.of R')) (ψ : T' ⟶ T)
    (hψ : ψ ≫ t = t') (x : SchemeHomOver t (baseChangeStr ι f)) :
    baseChangePointToBase ι (schemeHomOverComp ψ hψ x) =
      schemeHomOverComp ψ (by rw [← Category.assoc, hψ]) (baseChangePointToBase ι x) := by
  have eq := congrArg (overHomToSchemeHomOver (g := t' ≫ ι) (f := f))
    ((Over.mapPullbackAdj ι).homEquiv_naturality_left_symm (Y := Over.mk f)
      (Over.homMk ψ hψ : Over.mk t' ⟶ Over.mk t) (schemeHomOverToOverHom x))
  simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv] at eq
  exact eq

theorem baseChangePointToBase_comp_fibreRestrictAlong {B : Scheme.{u}}
    {g : B ⟶ Spec (CommRingCat.of R)} (φ : SchemeHomOver g f)
    {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')} (x : SchemeHomOver t' (baseChangeStr ι g))
      :
    baseChangePointToBase ι (NeronModelInfra.schemeHomOverComp x (fibreRestrictAlong ι f g φ)) =
      NeronModelInfra.schemeHomOverComp (baseChangePointToBase ι x) φ := by
  have eq := congrArg (overHomToSchemeHomOver (g := t' ≫ ι) (f := f))
    ((Over.mapPullbackAdj ι).homEquiv_naturality_right_symm
      (schemeHomOverToOverHom x) (schemeHomOverToOverHom φ))
  simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv] at eq
  exact eq

end GoodReductionJacobian.RelativeGroupLaw

end
