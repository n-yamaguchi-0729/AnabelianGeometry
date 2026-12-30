/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.OrdinaryPicardFieldInjectivity
public import Nyll.JacobianVarieties.Generalized.ModulusUnitFieldPoints
public import Nyll.JacobianVarieties.Generalized.ModulusUnitBoundaryInjective
public import Nyll.JacobianVarieties.Generalized.EmptyModulus

/-! # Ground-field rigidity of actual modulus Picard-zero classes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry.RelPicard
open AlgebraicGeometry.GeneralizedJacobian.ScalarFrames

attribute [local instance] filteredCommGrpHasColimitsOfShape

namespace AlgebraicGeometry.GeneralizedJacobian

variable {K : Type u} [Field K] {X D : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (i : D ⟶ X)
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  [IsFinite (i ≫ c)]

/-- Two actual rigidified classes over the original field with the same fppf
class are equal. This includes the empty modulus. -/
theorem modulusPicardZero_toSheafify_field_injective :
    Function.Injective ((toSheafify (Scheme.fppfTopology.over (Spec (.of K)))
      (modulusPicardZeroGroupPresheaf c i)).app (op (Over.mk (𝟙 (Spec (.of K)))))).hom := by
  let t := 𝟙 (Spec (.of K))
  let T := Over.mk t
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let P := modulusPicardZeroGroupPresheaf c i
  let a := toSheafify J P
  let p := forgetModulusZeroGroupPresheaf c i
  let Q := Unrigidified.zeroCommGrpPresheaf c
  let q := i ≫ c
  apply (injective_iff_map_eq_one (a.app (op T)).hom).mpr
  intro x hx
  have h : (p.app (op T)).hom x = 1 := by
    apply Unrigidified.zeroCommGrpPresheaf_toSheafify_field_injective c
    have hn := (ConcreteCategory.congr_hom (NatTrans.congr_app
      (toSheafify_naturality J p) (op T)) x).symm
    change ((sheafifyMap J p).app (op T)).hom ((a.app (op T)).hom x) =
      ((toSheafify J Q).app (op T)).hom ((p.app (op T)).hom x) at hn
    rw [hx, map_one] at hn
    exact hn.symm.trans (((toSheafify J Q).app (op T)).hom.map_one).symm
  have htriv : RigidifiedLineBundle.IsGloballyTrivial (modulusBaseChange c i T.hom) x.val := by
    obtain ⟨M, hM⟩ := Quotient.exists_rep x.val
    have hM' : RigidifiedLineBundle.classOf M = x.val := hM
    rw [← hM']
    let L : Unrigidified.LineBundle c t := ⟨M.L, M.isInvertible⟩
    have hL : (Quot.mk _ L : Unrigidified.Classes c t) =
        Quot.mk _ ⟨𝟙_ (pullback c t).Modules, Scheme.Modules.IsInvertible.unit _⟩ := by
      have h' := congrArg Subtype.val h
      change forgetModulusClasses c i t x.val =
        Quot.mk _ ⟨𝟙_ (pullback c t).Modules, Scheme.Modules.IsInvertible.unit _⟩ at h'
      rw [← hM'] at h'
      exact h'
    exact Unrigidified.nonempty_iso_unit_of_trivial_class c t L hL
  rcases isEmpty_or_nonempty D with hD | hD
  · have : IsEmpty D := hD
    have : IsEmpty (pullback (i ≫ c) T.hom : Scheme) :=
      Function.isEmpty (pullback.fst (i ≫ c) T.hom)
    obtain ⟨M, hM⟩ := Quotient.exists_rep x.val
    have hM' : RigidifiedLineBundle.classOf M = x.val := hM
    rw [← hM'] at htriv
    obtain ⟨e⟩ := htriv
    apply Subtype.ext
    rw [← hM']
    exact (RigidifiedLineBundle.classOf_eq_iff _ _).mpr ⟨EmptyModulus.compatibleIso e⟩
  · have : IsFinite q := inferInstanceAs (IsFinite (i ≫ c))
    have : Nonempty D := hD
    obtain ⟨v, hv⟩ := (Set.ext_iff.mp (modulusUnitQuotientBoundary_range c i T) x).mpr htriv
    let δ := modulusUnitBoundaryPresheaf c i
    let U := liftedModulusUnitQuotientGroupPresheaf q
    let v' : U.obj (op T) := ULift.up v
    have hv' : (δ.app (op T)).hom v' = x := hv
    have hnat := (ConcreteCategory.congr_hom (NatTrans.congr_app
      (toSheafify_naturality J δ) (op T)) v').symm
    change ((modulusUnitBoundarySheaf c i).hom.app (op T)).hom
        (((toSheafify J U).app (op T)).hom v') =
      (a.app (op T)).hom ((δ.app (op T)).hom v') at hnat
    rw [hv', hx] at hnat
    have hmono : Function.Injective ((modulusUnitBoundarySheaf c i).hom.app (op T)).hom := by
      have : Mono (modulusUnitBoundarySheaf c i).hom :=
        inferInstanceAs (Mono ((sheafToPresheaf J CommGrpCat.{u + 1}).map
          (modulusUnitBoundarySheaf c i)))
      exact (CommGrpCat.mono_iff_injective _).mp inferInstance
    have hunit := hmono (hnat.trans (map_one _).symm)
    have hv1 : v' = 1 := (modulusUnitQuotient_toSheafify_field_bijective q).injective
      (hunit.trans (map_one _).symm)
    rw [← hv', hv1, map_one]

end AlgebraicGeometry.GeneralizedJacobian
