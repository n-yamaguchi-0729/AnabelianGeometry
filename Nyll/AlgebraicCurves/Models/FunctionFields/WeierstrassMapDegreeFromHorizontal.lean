/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.WeierstrassFunctionFieldCoordinate
public import Mathlib.Algebra.Field.ULift
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The degree of a Weierstrass map from its horizontal coordinate -/

@[expose] public section

noncomputable section

open Polynomial

namespace WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W V : Affine K)

/-- If a function field map carries the horizontal coordinate into the
original horizontal rational field, its degree is the horizontal degree. -/
theorem functionFieldMap_finrank_eq_horizontal
    {g : RatFunc K} (hg : Transcendental K g) :
    letI := W.functionFieldAlgebra
    letI := V.functionFieldAlgebra
    ∀ (f : V.FunctionField →ₐ[K] W.FunctionField),
    f V.functionFieldX = W.rationalFunctionFieldMap g →
    letI := f.toRingHom.toAlgebra
    Module.finrank V.FunctionField W.FunctionField =
      Module.finrank (IntermediateField.adjoin K {g}) (RatFunc K) := by
  let : Algebra K W.FunctionField := W.functionFieldAlgebra
  let : Algebra K V.FunctionField := V.functionFieldAlgebra
  intro f hF
  let : Algebra V.FunctionField W.FunctionField := f.toRingHom.toAlgebra
  let R := RatFunc K
  let J₀ := IntermediateField.adjoin K {g}
  let J := ULift.{0} J₀
  let l : J ≃+* J₀ := ULift.ringEquiv
  let e₀ : R ≃ₐ[K] J₀ := RatFunc.algEquivOfTranscendental g hg
  let e : R ≃+* J := e₀.toRingEquiv.trans l.symm
  let j : J →+* R := J₀.val.toRingHom.comp l.toRingHom
  let ψ : J →+* W.FunctionField := W.rationalFunctionFieldMap.comp j
  let φ : J →+* V.FunctionField := V.rationalFunctionFieldMap.comp e.symm.toRingHom
  let aJR : Algebra J R := j.toAlgebra
  let aJW : Algebra J W.FunctionField := ψ.toAlgebra
  let aJV : Algebra J V.FunctionField := φ.toAlgebra
  let : Algebra J R := aJR
  let : Algebra J W.FunctionField := aJW
  let : Algebra J V.FunctionField := aJV
  let : Module J R := aJR.toModule
  let : Module J W.FunctionField := aJW.toModule
  let : Module J V.FunctionField := aJV.toModule
  let : SMul J R := aJR.toSMul
  let : SMul J W.FunctionField := aJW.toSMul
  let : SMul J V.FunctionField := aJV.toSMul
  let : Algebra R W.FunctionField := W.rationalFunctionFieldAlgebra
  let : Algebra R V.FunctionField := V.rationalFunctionFieldAlgebra
  have hX : j (e RatFunc.X) = g := RatFunc.algEquivOfTranscendental_X g hg
  have hR : ψ.comp e.toRingHom = f.toRingHom.comp V.rationalFunctionFieldMap := by
    apply IsFractionRing.ringHom_ext (A := K[X])
    have hComp : (ψ.comp e.toRingHom).comp (algebraMap K[X] R) =
        (f.toRingHom.comp V.rationalFunctionFieldMap).comp (algebraMap K[X] R) := by
      apply Polynomial.ringHom_ext
      · intro a
        change ψ (e (algebraMap K[X] R (C a))) = f (V.rationalFunctionFieldMap
          (algebraMap K[X] R (C a)))
        change W.rationalFunctionFieldMap (J₀.val (e₀ (algebraMap K R a))) =
          f (V.rationalFunctionFieldMap (algebraMap K R a))
        rw [e₀.commutes, V.rationalFunctionFieldMap_coefficients, f.commutes]
        change W.rationalFunctionFieldMap (algebraMap K R a) = _
        exact W.rationalFunctionFieldMap_coefficients a
      · change ψ (e (algebraMap K[X] R X)) = f (V.rationalFunctionFieldMap (algebraMap K[X] R X))
        rw [RatFunc.algebraMap_X, V.rationalFunctionFieldMap_X, hF]
        exact congrArg W.rationalFunctionFieldMap hX
    exact RingHom.congr_fun hComp
  have hV : ψ = f.toRingHom.comp φ := by
    apply RingHom.ext
    intro z
    obtain ⟨t, rfl⟩ := e.surjective z
    change ψ (e t) = f (V.rationalFunctionFieldMap (e.symm (e t)))
    rw [e.symm_apply_apply]
    exact RingHom.congr_fun hR t
  let : IsScalarTower J V.FunctionField W.FunctionField := IsScalarTower.of_algebraMap_eq' hV
  let : IsScalarTower J R W.FunctionField := IsScalarTower.of_algebraMap_eq' rfl
  have hQ : Module.finrank J V.FunctionField = 2 :=
    (Algebra.finrank_eq_of_equiv_equiv e.symm
      (RingEquiv.refl V.FunctionField) rfl).trans V.affineFunctionField_finrank_ratFunc
  have hJ : Module.finrank J R = Module.finrank J₀ R :=
    Algebra.finrank_eq_of_equiv_equiv l (RingEquiv.refl R) rfl
  let : Module.Free J R := Module.Free.of_basis (Module.Basis.ofVectorSpace J R)
  let : Module.Free J V.FunctionField :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace J V.FunctionField)
  have a := Module.finrank_mul_finrank J R W.FunctionField
  have c := Module.finrank_mul_finrank J V.FunctionField W.FunctionField
  rw [W.affineFunctionField_finrank_ratFunc] at a
  rw [hQ] at c
  change Module.finrank V.FunctionField W.FunctionField = Module.finrank J₀ R
  omega

end WeierstrassCurve.Affine
