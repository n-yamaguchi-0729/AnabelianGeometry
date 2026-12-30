/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.Unrigidified
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.UnrigidifiedAlgEquivZero
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Relative classes under scalar extension -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory SmoothProperCurve BaseChange

namespace Unrigidified

variable {R : Type u} [CommRing R] {C T : Scheme.{u}}
  (c : C ⟶ Spec (.of R)) (R' : Type u) [CommRing R'] [Algebra R R']

section Change

variable {Y : Scheme.{u}} {d : Y ⟶ Spec (.of R')} {s : T ⟶ Spec (.of R)}
  {t : T ⟶ Spec (.of R')}

/-- Change the total space of a family, keeping the test scheme fixed. -/
def alongTestMap (f : pullback d t ⟶ pullback c s) (M : LineBundle c s) : LineBundle d t :=
  ⟨_, M.property.pullback f⟩

omit [Algebra R R'] in
theorem baseTwist_map (f : pullback d t ⟶ pullback c s)
    (commutes : f ≫ pullback.snd c s = pullback.snd d t)
    {M N : LineBundle c s} (h : BaseTwist c s M N) :
    BaseTwist d t (alongTestMap c R' f M) (alongTestMap c R' f N) := by
  obtain ⟨Q, inv, i⟩ := h
  let u := (Scheme.Modules.pullbackComp f (pullback.snd c s)).app Q ≪≫
    (Scheme.Modules.pullbackCongr commutes).app Q
  exact ⟨Q, inv, i.map fun j => (Scheme.Modules.pullback f).mapIso j ≪≫
    Scheme.Modules.pullbackTensorObjIso f _ _ ≪≫ (u ⊗ᵢ Iso.refl _)⟩

end Change

/-- View a bundle on the base change as a bundle over the composite test map. -/
def restrictBundle {t : T ⟶ Spec (.of R')} (M : LineBundle (baseChange R c R') t) :
    LineBundle c (t ≫ specMap R R') :=
  alongTestMap (baseChange R c R') R (κ c R' t).inv M

/-- Transport a bundle on the composite test family to the base change. -/
def extendBundle {t : T ⟶ Spec (.of R')} (M : LineBundle c (t ≫ specMap R R')) :
    LineBundle (baseChange R c R') t :=
  alongTestMap c R' (κ c R' t).hom M

theorem baseTwist_restrict {T : Scheme.{u}} {t : T ⟶ Spec (.of R')}
    {M N : LineBundle (baseChange R c R') t} (h : BaseTwist (baseChange R c R') t M N) :
    BaseTwist c (t ≫ specMap R R') (restrictBundle c R' M) (restrictBundle c R' N) :=
  baseTwist_map (baseChange R c R') R (κ c R' t).inv
    ((Iso.inv_comp_eq _).mpr (κ_hom_snd c R' t).symm) h

theorem baseTwist_extend {T : Scheme.{u}} {t : T ⟶ Spec (.of R')}
    {M N : LineBundle c (t ≫ specMap R R')} (h : BaseTwist c (t ≫ specMap R R') M N) :
    BaseTwist (baseChange R c R') t (extendBundle c R' M) (extendBundle c R' N) :=
  baseTwist_map c R' (κ c R' t).hom (κ_hom_snd c R' t) h

/-- Base change identifies the two sets of relative line bundle classes. -/
def baseChangeClassesEquiv (t : T ⟶ Spec (.of R')) :
    Classes (baseChange R c R') t ≃ Classes c (t ≫ specMap R R') where
  toFun := Quot.map (restrictBundle c R') (fun _ _ h => baseTwist_restrict c R' h)
  invFun := Quot.map (extendBundle c R') (fun _ _ h => baseTwist_extend c R' h)
  left_inv x := Quot.inductionOn x fun M => Quot.sound (baseTwist_of_iso
    (Scheme.Modules.isoPullbackInvOfIso (κ c R' t).symm (N := M.val) (Iso.refl _)).symm)
  right_inv x := Quot.inductionOn x fun M => Quot.sound (baseTwist_of_iso
    (Scheme.Modules.isoPullbackInvOfIso (κ c R' t) (N := M.val) (Iso.refl _)).symm)

/-- The presheaf of relative classes commutes with scalar extension. -/
def baseChangeIso :
    presheaf (baseChange R c R') ≅ (Over.map (specMap R R')).op ⋙ presheaf c :=
  NatIso.ofComponents (fun X => (baseChangeClassesEquiv c R' X.unop.hom).toIso) fun {X Y} f => by
    apply TypeCat.homEquiv.injective
    funext x
    let ψ : SchemeHomOver Y.unop.hom X.unop.hom := overHomToSchemeHomOver f.unop
    exact Quot.inductionOn x fun M => Quot.sound (baseTwist_of_iso
      (Stacks.Cech.pullbackSquareIso _ _ _ _ (baseChangeSnd_κ_inv c R' ψ).symm M.val))

theorem fibrewiseZero_restrict_iff {T : Scheme.{u}} {t : T ⟶ Spec (.of R')}
    (M : LineBundle (baseChange R c R') t) :
    FibrewiseZero (restrictBundle c R' M) ↔ FibrewiseZero M :=
  testAtPoints_iff (κ c R' t) (κ_hom_snd c R' t) M.val

theorem classesZero_baseChange_iff {T : Scheme.{u}} (t : T ⟶ Spec (.of R'))
    (x : Classes (baseChange R c R') t) :
    classesZero (t ≫ specMap R R') (baseChangeClassesEquiv c R' t x) ↔ classesZero t x :=
  Quot.inductionOn x fun M => fibrewiseZero_restrict_iff c R' M

/-- Base change identifies the degree-zero relative classes. -/
def zeroBaseChangeClassesEquiv (t : T ⟶ Spec (.of R')) :
    {x : Classes (baseChange R c R') t // classesZero t x} ≃
      {x : Classes c (t ≫ specMap R R') // classesZero (t ≫ specMap R R') x} :=
  (baseChangeClassesEquiv c R' t).subtypeEquiv fun x => (classesZero_baseChange_iff c R' t x).symm

/-- The presheaf of degree-zero classes commutes with scalar extension. -/
def zeroBaseChangeIso :
    zeroPresheaf (baseChange R c R') ≅ (Over.map (specMap R R')).op ⋙ zeroPresheaf c :=
  NatIso.ofComponents (fun X => (zeroBaseChangeClassesEquiv c R' X.unop.hom).toIso) fun f => by
    apply TypeCat.homEquiv.injective
    exact funext fun x => Subtype.ext
      (congrArg (fun a => a x.val) ((baseChangeIso c R').hom.naturality f))

end Unrigidified

end AlgebraicGeometry.RelPicard

end
