/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.ExteriorPower.Det
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.TransportSectionTwistBaseChangeIso
public import Nyll.SchemeTheory.Modules.Functoriality.PushforwardHomCompIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify

/-! # Base change for the theta bundle -/

public section

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard

open BaseChange

/-- Changing the coefficient scheme commutes with the Picard transform before
any choice of twist or exterior degree. -/
theorem transformToBase {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {C T : Scheme.{u}} (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 _) c)
    (t : T ⟶ Spec (.of B))
    (M : RigidifiedLineBundle (baseChange R c B) (sectionBaseChange B ε) t)
    (F : (pullback (baseChange R c B) t).Modules) :
    Nonempty ((picardTransform _ _ t M).obj F ≅
      (picardTransform c ε (t ≫ specMap R B) (toR c ε B M)).obj
        ((Scheme.Modules.pullback (κ c B t).inv).obj F)) := by
  let e := κ c B t
  let p := pullback.snd c (t ≫ specMap R B)
  let transport := Stacks.Conormal.AffineShape.pullbackIsoPushforwardInv e.symm
  let tensor := Scheme.Modules.pullbackTensorObjIso e.inv M.L F
  exact ⟨(Scheme.Modules.pushforwardCongr (κ_hom_snd c B t).symm).app _ ≪≫
    (Scheme.Modules.pushforwardComp e.hom p).symm.app _ ≪≫
    (Scheme.Modules.pushforward p).mapIso (transport.symm.app _ ≪≫ tensor)⟩

theorem nonempty_thetaBundle_baseChange_iso_thetaBundle_toR
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (R' : Type u) [CommRing R'] [Algebra R R'] {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
    (M : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t') (r n : ℕ) :
    Nonempty (thetaBundle (baseChange R c R') (sectionBaseChange R' ε) t' M r n ≅
      thetaBundle c ε (t' ≫ specMap R R') (BaseChange.toR c ε R' M) r n) := by
  obtain ⟨twist⟩ := nonempty_transport_sectionTwist_baseChange_iso R c ε R' t' r
  obtain ⟨comparison⟩ := transformToBase c ε t' M
    (sectionTwist (baseChange R c R') (sectionBaseChange R' ε) t' r)
  let P := picardTransform c ε (t' ≫ specMap R R') (toR c ε R' M)
  let iso := comparison ≪≫ P.mapIso twist
  let detIso := (Scheme.Modules.sheafifiedExteriorPower T n).mapIso iso
  exact ⟨Scheme.Modules.dualMapIso detIso⟩

end AlgebraicGeometry.RelPicard
