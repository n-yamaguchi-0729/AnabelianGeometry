/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleTrivialityFieldExtension
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.RigidifiedDescentData
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.UnrigidifiedBaseTwist
public import Nyll.JacobianVarieties.Generalized.PicardZeroForgetfulGroup
public import Nyll.SchemeTheory.Modules.Invertible.Field
public import Nyll.SchemeTheory.Topology.FppfFiniteExtensionPoint

/-! # Actual ordinary Picard classes inject into field-valued sheaf sections -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite NeronModelInfra
open AlgebraicGeometry.RelPicard

attribute [local instance] filteredCommGrpHasColimitsOfShape

namespace AlgebraicGeometry.RelPicard.Unrigidified

/-- Over a field, a line bundle in the trivial relative class is itself trivial. -/
theorem nonempty_iso_unit_of_trivial_class
    {R A : Type u} [CommRing R] [Field A] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of R)) (t : Spec (.of A) ⟶ Spec (.of R))
    (M : LineBundle c t)
    (h : (Quot.mk _ M : Classes c t) =
      Quot.mk _ ⟨𝟙_ (pullback c t).Modules, Scheme.Modules.IsInvertible.unit _⟩) :
    Nonempty (M.val ≅ 𝟙_ (pullback c t).Modules) := by
  obtain ⟨Q, hQ, ⟨e⟩⟩ := (classes_eq_iff_baseTwist c t _ M).mp h.symm
  obtain ⟨eQ⟩ := hQ.nonempty_iso_tensorUnit_of_field A Q
  exact ⟨e ≪≫ whiskerRightIso
    (((Scheme.Modules.pullback (pullback.snd c t)).mapIso eQ) ≪≫
      Scheme.Modules.pullbackUnitIso (pullback.snd c t)) _ ≪≫ λ_ _⟩

variable {K : Type u} [Field K] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]

/-- Base change to a field extension reflects equality of actual ordinary
Picard-zero classes. -/
theorem zeroCommGrpPresheaf_fieldExtension_injective
    (A : Type u) [Field A] [Algebra K A] :
    let t := 𝟙 (Spec (.of K))
    let s := Scheme.TwoAffineOpenCover.specMap K A
    let g : Over.mk (s ≫ t) ⟶ Over.mk t := Over.homMk s rfl
    Function.Injective ((zeroCommGrpPresheaf c).map g.op).hom := by
  dsimp only
  let t := 𝟙 (Spec (.of K))
  let s := Scheme.TwoAffineOpenCover.specMap K A
  let g : Over.mk (s ≫ t) ⟶ Over.mk t := Over.homMk s rfl
  apply (injective_iff_map_eq_one ((zeroCommGrpPresheaf c).map g.op).hom).mpr
  rintro ⟨x, hx⟩ h
  induction x using Quot.ind with
  | _ M =>
    let ψ : SchemeHomOver (s ≫ t) t := ⟨s, rfl⟩
    let hM := congrArg Subtype.val h
    change (Quot.mk _ (pullbackAlong ψ M) : Classes c (s ≫ t)) =
      Quot.mk _ ⟨𝟙_ (pullback c (s ≫ t)).Modules, Scheme.Modules.IsInvertible.unit _⟩ at hM
    obtain ⟨eM⟩ := nonempty_iso_unit_of_trivial_class c (s ≫ t) _ hM
    let X := pullback c t
    let π : X ⟶ Spec (.of K) := pullback.snd c t
    let f := baseChangeSnd c ψ
    have hp : IsPullback f (pullback.snd c (s ≫ t)) π s :=
      RigidifiedDescent.isPullback_baseChangeSnd_snd c ψ
    let e := hp.isoPullback
    let p := pullback.fst π s
    have hM' : Nonempty ((Scheme.Modules.pullback p).obj M.val ≅
        𝟙_ (pullback π s).Modules) :=
      ⟨(Scheme.Modules.pullbackCongr hp.isoPullback_inv_fst.symm).app M.val ≪≫
        ((Scheme.Modules.pullbackComp e.inv f).app M.val).symm ≪≫
          (Scheme.Modules.pullback e.inv).mapIso eM ≪≫
            Scheme.Modules.pullbackUnitIso e.inv⟩
    have : IsIntegral X :=
      GeometricallyIntegral.geometrically_isIntegral (f := c) t _ _ (IsPullback.of_hasPullback c t)
    have : IsProper π := inferInstanceAs (IsProper (pullback.snd c t))
    have : SmoothOfRelativeDimension 1 π :=
      inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd c t))
    have : GeometricallyIntegral π := inferInstanceAs (GeometricallyIntegral (pullback.snd c t))
    obtain ⟨𝒱⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_field K π
    obtain ⟨e₀⟩ := Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_fieldExtension
      π 𝒱 A M.val M.property hM'
    apply Subtype.ext
    exact Quot.sound (baseTwist_of_iso e₀)

/-- The actual ordinary Picard-zero class of a line bundle over the ground
field is detected by its fppf sheafification. -/
theorem zeroCommGrpPresheaf_toSheafify_field_injective :
    let t := 𝟙 (Spec (.of K))
    let J := Scheme.fppfTopology.over (Spec (.of K))
    Function.Injective ((toSheafify J (zeroCommGrpPresheaf c)).app (op (Over.mk t))).hom := by
  dsimp only
  let t := 𝟙 (Spec (.of K))
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let a := toSheafify J (zeroCommGrpPresheaf c)
  intro x y h
  obtain ⟨A, _, _, -, hA⟩ := Scheme.exists_finiteExtension_map_eq_of_fppf_locallyInjective
    (Functor.whiskerRight a (_root_.CategoryTheory.forget CommGrpCat.{u + 1})) t x y h
  exact zeroCommGrpPresheaf_fieldExtension_injective c A hA

end AlgebraicGeometry.RelPicard.Unrigidified
