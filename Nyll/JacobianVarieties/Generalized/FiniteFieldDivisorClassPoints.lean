/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Divisors.CartierPointSums
public import Nyll.AlgebraicCurves.Geometry.Picard.FiniteField.FiniteFieldDegreeOne
public import Nyll.JacobianVarieties.Generalized.DivisorClassPoints
public import Nyll.JacobianVarieties.Generalized.ModulusPicardFieldInjectivity
public import Nyll.JacobianVarieties.Generalized.ModulusPicardFieldLifting
public import Nyll.JacobianVarieties.Generalized.OrdinaryPicardNormFieldExtension

/-! # Full-modulus degree-zero divisor classes and generalized Jacobian points over finite fields -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry AlgebraicGeometry.GeneralizedJacobian AlgebraicGeometry.RelPicard
open AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits Opposite NeronModelInfra

attribute [local instance] filteredCommGrpHasColimitsOfShape

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

section Ordinary

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F] [IsCurveOver K F]
  (M : CurveModel K F) [GeometricallyIntegral M.toBase]

omit [IsCurveOver K F] in
/-- The ordinary Picard-zero group is already represented by actual relative
line bundles on the ground-field test if the curve has a divisor of degree one. -/
theorem ordinaryPicardZero_toSheafify_field_surjective_of_degree_one
    (D : Divisor K F) (hD : Divisor.degree D = 1) :
    Function.Surjective ((toSheafify (Scheme.fppfTopology.over (Spec (.of K)))
      (Unrigidified.zeroCommGrpPresheaf M.toBase)).app (op (Over.mk (𝟙 (Spec (.of K)))))).hom := by
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let T := op (Over.mk (𝟙 (Spec (.of K))))
  let P := Unrigidified.zeroCommGrpPresheaf M.toBase
  let H := (GeneralizedJacobian.ordinaryRelativePicardZeroGroupSheaf M.toBase).obj
  let η : P.obj T →* H.obj T := ((toSheafify J P).app T).hom
  change ∀ y : H.obj T, ∃ x, η x = y
  intro y
  have hp (w : Place K F) : y ^ w.deg ∈ η.range := by
    let x := M.placeEquiv.symm w
    let κ : Type u := M.C.residueField x.val
    let : Algebra K κ := (Modulus.residueBase M.toBase x.val).toAlgebra
    have : Module.Finite K κ := Modulus.residueBase_finite M.toBase x.val x.property
    let f := M.C.fromSpecResidueField x.val
    have hf : f ≫ M.toBase = specMap K κ :=
      Modulus.fromSpecResidueField_comp_residueBase M.toBase x.val
    let ε : SchemeHomOver (𝟙 (Spec (.of κ))) (baseChange K M.toBase κ) :=
      ⟨pullback.lift f (𝟙 _) (hf.trans (Category.id_comp _).symm), pullback.lift_snd _ _ _⟩
    have hd := (Modulus.closedPointIdeal_finite_and_finrank M.toBase x.val x.property).2
      (IsLocalRing.closedPoint K)
    have hw := (M.closedPointIdeal_finite_and_finrank x).2 (IsLocalRing.closedPoint K)
    have hdeg : Module.finrank K κ = w.deg :=
      hd.symm.trans (hw.trans (congrArg Place.deg (M.placeEquiv.apply_symm_apply w)))
    have h := Unrigidified.zeroCommGrpPresheaf_toSheafify_mem_range_pow_of_section M.toBase κ ε y
    change y ^ Module.finrank K κ ∈ η.range at h
    rwa [hdeg] at h
  have hz (E : Divisor K F) : y ^ Divisor.degree E ∈ η.range := by
    induction E using Finsupp.induction with
    | zero =>
      rw [map_zero, zpow_zero]
      exact η.range.one_mem
    | single_add v n E hv hn ih =>
      rw [map_add, Divisor.degree_single, zpow_add, mul_comm n, zpow_mul]
      exact η.range.mul_mem (η.range.zpow_mem (by simpa only [zpow_natCast] using hp v) n) ih
  have h := hz D
  rw [hD, zpow_one] at h
  exact h

/-- Actual ordinary Picard-zero classes represent all fppf points of a curve model
over its full finite field of constants. -/
theorem ordinaryPicardZero_toSheafify_field_surjective_of_finite_constants
    [Finite K] [Algebra.EssFiniteType K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hC : ConstantsAreBase K F) :
    Function.Surjective ((toSheafify (Scheme.fppfTopology.over (Spec (.of K)))
      (Unrigidified.zeroCommGrpPresheaf M.toBase)).app (op (Over.mk (𝟙 (Spec (.of K)))))).hom := by
  obtain ⟨D, hD⟩ := AlgebraicCurve.exists_divisor_degree_one_of_finite_constants hfg hC
  exact M.ordinaryPicardZero_toSheafify_field_surjective_of_degree_one D hD

end Ordinary

section Modulus

variable {K : Type u} [Field K] [Finite K] {F : Type v} [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] (M : CurveModel K F)
  [GeometricallyIntegral M.toBase]
  (hfg : ∃ x : F, Transcendental K x ∧
    FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
  (hC : ConstantsAreBase K F)
  {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of K))))

/-- The actual ground-field rigidified classes give exactly the ground-field points
of the fppf Picard-zero sheaf. -/
noncomputable def modulusPicardZeroFieldEquivOfFiniteConstants :
    let T := Over.mk (𝟙 (Spec (.of K)))
    modulusPicardZeroSubgroup M.toBase (modulusCurveMap D) T ≃*
      (modulusPicardZeroGroupSheaf M.toBase (modulusCurveMap D)).obj.obj (op T) := by
  let J := Scheme.fppfTopology.over (Spec (.of K))
  let T := op (Over.mk (𝟙 (Spec (.of K))))
  let i := modulusCurveMap D
  have : IsFinite (i ≫ M.toBase) := by
    change IsFinite (modulusCurveMap D ≫ M.toBase)
    rw [modulusCurveMap_toBase]
    exact D.isFinite
  exact MulEquiv.ofBijective ((toSheafify J (modulusPicardZeroGroupPresheaf M.toBase i)).app T).hom
    ⟨modulusPicardZero_toSheafify_field_injective M.toBase i,
      modulusPicardZero_toSheafify_field_surjective_of_ordinary M.toBase i
        (M.ordinaryPicardZero_toSheafify_field_surjective_of_finite_constants hfg hC)⟩

open scoped CategoryTheory.MonObj in
/-- Full-modulus degree-zero divisor classes are the points of the generalized
Jacobian over the finite constant field, including the case of empty modulus. -/
noncomputable def divisorClassPointEquivOfFiniteConstants :
    (M.functionFieldModulus D).ClassGroupZero ≃+
    Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ (groupScheme M.toBase D).X) :=
  (M.divisorClassPicardZeroEquiv D).trans
    ((M.modulusPicardZeroFieldEquivOfFiniteConstants hfg hC D).trans
      (pointEquiv M.toBase D _).symm).toAdditive

end Modulus

end AlgebraicCurve.CurveModel
