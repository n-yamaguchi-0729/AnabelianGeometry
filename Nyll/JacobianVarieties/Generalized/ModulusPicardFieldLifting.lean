/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertibleTrivialityFiniteFieldScheme
public import Nyll.JacobianVarieties.Generalized.EmptyModulusZero
public import Nyll.JacobianVarieties.Generalized.ModulusKernelExactness
public import Nyll.JacobianVarieties.Generalized.ModulusUnitFieldPoints

/-! # Lifting field-valued modulus Picard-zero points from ordinary points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.RelPicard
open AlgebraicGeometry.GeneralizedJacobian.ScalarFrames

attribute [local instance] filteredCommGrpHasColimitsOfShape

namespace AlgebraicGeometry.GeneralizedJacobian

variable {K : Type u} [Field K] {X D : Scheme.{u}}
  (c : X ⟶ Spec (.of K)) (i : D ⟶ X) [IsFinite (i ≫ c)]

/-- Over a field every actual relative Picard-zero class admits a rigidification along a
finite modulus. -/
theorem forgetModulusZeroGroupPresheaf_field_surjective :
    Function.Surjective ((forgetModulusZeroGroupPresheaf c i).app
      (op (Over.mk (𝟙 (Spec (.of K)))))).hom := by
  let t := 𝟙 (Spec (.of K))
  let T := Over.mk t
  intro x
  obtain ⟨L, hL⟩ := Quot.exists_rep x.val
  let j := modulusBaseChange c i t
  obtain ⟨e⟩ := (L.property.pullback j).nonempty_iso_unit_of_finite_over_field
    (pullback.snd (i ≫ c) t)
  let M : RigidifiedLineBundle j := ⟨L.val, L.property, e⟩
  have hm : forgetModulusClasses c i t (RigidifiedLineBundle.classOf M) = x.val := hL
  refine ⟨⟨RigidifiedLineBundle.classOf M, ?_⟩, Subtype.ext hm⟩
  change Unrigidified.classesZero T.hom
    (forgetModulusClasses c i t (RigidifiedLineBundle.classOf M))
  rw [hm]
  exact x.property

variable [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIrreducible c]

/-- Over a field, lifting ordinary Picard-zero points to actual line bundles suffices
to lift modulus Picard-zero points to actual rigidified line bundles. -/
theorem modulusPicardZero_toSheafify_field_surjective_of_ordinary
    (hOrd : Function.Surjective ((toSheafify (Scheme.fppfTopology.over (Spec (.of K)))
      (Unrigidified.zeroCommGrpPresheaf c)).app (op (Over.mk (𝟙 (Spec (.of K)))))).hom) :
    Function.Surjective ((toSheafify (Scheme.fppfTopology.over (Spec (.of K)))
      (modulusPicardZeroGroupPresheaf c i)).app (op (Over.mk (𝟙 (Spec (.of K)))))).hom := by
  let T := op (Over.mk (𝟙 (Spec (.of K))))
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let P := modulusPicardZeroGroupPresheaf c i
  let Q := Unrigidified.zeroCommGrpPresheaf c
  let p := forgetModulusZeroGroupPresheaf c i
  let f := ((forgetModulusZeroGroupSheaf c i).hom.app T).hom
  let a : P.obj T →* (modulusPicardZeroGroupSheaf c i).obj.obj T := ((toSheafify J P).app T).hom
  let b := ((toSheafify J Q).app T).hom
  change ∀ y : (modulusPicardZeroGroupSheaf c i).obj.obj T, ∃ z, a z = y
  intro y
  obtain ⟨x, hx⟩ := hOrd (f y)
  obtain ⟨z, hz⟩ := forgetModulusZeroGroupPresheaf_field_surjective c i x
  have hza : f (a z) = f y := by
    have h := (ConcreteCategory.congr_hom
      (NatTrans.congr_app (toSheafify_naturality J p) T) z).symm
    change f (a z) = b ((p.app T).hom z) at h
    exact h.trans ((congrArg b hz).trans hx)
  rcases isEmpty_or_nonempty D with hD | hD
  · have : IsEmpty D := hD
    have : IsIso (forgetModulusZeroGroupSheaf c i) :=
      EmptyModulus.isIso_forgetModulusZeroGroupSheaf c i
    have hf : Function.Injective f := (ConcreteCategory.bijective_of_isIso
      (((sheafToPresheaf J CommGrpCat.{u + 1}).mapIso
        (asIso (forgetModulusZeroGroupSheaf c i))).app T).hom).injective
    exact ⟨z, hf hza⟩
  · have : Nonempty D := hD
    have : IsFinite (i ≫ c) := inferInstance
    let U := liftedModulusUnitQuotientGroupPresheaf (i ≫ c)
    let δ := modulusUnitBoundaryPresheaf c i
    have hk : y / a z ∈ {w | f w = 1} := by
      change f (y / a z) = 1
      exact (f.map_div y (a z)).trans
        ((congrArg (f y / ·) hza).trans (div_self' (f y)))
    obtain ⟨v, hv⟩ := (Set.ext_iff.mp (modulusUnitBoundarySheaf_range c i T.unop)
      (y / a z)).mpr hk
    obtain ⟨w, hw⟩ := (modulusUnitQuotient_toSheafify_field_bijective (i ≫ c)).surjective v
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (toSheafify_naturality J δ) T) w
    change a ((δ.app T).hom w) =
      ((modulusUnitBoundarySheaf c i).hom.app T).hom (((toSheafify J U).app T).hom w) at h
    rw [hw, hv] at h
    refine ⟨(δ.app T).hom w * z, ?_⟩
    rw [map_mul, h, div_mul_cancel]

end AlgebraicGeometry.GeneralizedJacobian
