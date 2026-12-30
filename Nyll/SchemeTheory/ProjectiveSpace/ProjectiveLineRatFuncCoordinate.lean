/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.ProjectiveSpaceIntegral
public import Nyll.SchemeTheory.ProjectiveSpace.ProjectiveLineSmooth
public import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.RatFunc.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.AwayRatio
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ProjectiveLineFunctionField

/-! # The coordinate x₀/x₁ on the polynomial Proj model

Identify the chart by evaluating its two homogeneous coordinates at X and 1.
The Stacks affine-line function-field equivalence then transfers to this
model by the open immersion. -/

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve TopologicalSpace
open HomogeneousLocalization

local instance projectiveLineAffineFunctionFieldAlgebra
    (R : Type u) [CommRing R] [IsDomain R] :
    Algebra R (Spec (CommRingCat.of R)).functionField :=
  AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (CommRingCat.of R)

namespace AlgebraicCurve

/-- The actual structural map on an affine domain agrees with the canonical
map through that domain into its function field. -/
theorem baseToFunctionField_specMap_algebraMap
    {k A : Type u} [Field k] [CommRing A] [IsDomain A] [Algebra k A] (a : k) :
    baseToFunctionField (Spec.map (CommRingCat.ofHom (algebraMap k A))) a =
      algebraMap A (Spec (CommRingCat.of A)).functionField (algebraMap k A a) := by
  let X := Spec (CommRingCat.of A)
  let ρ := CommRingCat.ofHom (algebraMap k A)
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  exact congrArg (fun h : CommRingCat.of k ⟶ Γ(X, ⊤) =>
    X.germToFunctionField ⊤ (h a)) (Scheme.ΓSpecIso_inv_naturality ρ).symm

end AlgebraicCurve

namespace AlgebraicGeometry.ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

/-- The polynomial generator maps to the normalized first coordinate. -/
def projectiveLinePolynomialChartEquiv :
    Polynomial k ≃ₐ[k] Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.X (1 : Fin 2)) := by
  let b := fun i : Fin 2 => if i = 0 then (Polynomial.X : Polynomial k) else 1
  have eval := exists_algHom_away_apply_ratio_eq k 1 1 b rfl
  let f := Polynomial.aeval (R := k) (ratio k 1 1 0)
  have left : eval.choose (ratio k 1 1 0) = Polynomial.X :=
    eval.choose_spec 0
  refine AlgEquiv.ofAlgHom f eval.choose ?_ ?_
  · apply AlgHom.ext_of_adjoin_eq_top (adjoin_range_ratio k 1 1)
    rintro _ ⟨i, rfl⟩
    rcases (show i = 0 ∨ i = 1 by decide +revert) with rfl | rfl
    · rw [AlgHom.comp_apply, left, show f = _ from rfl, Polynomial.aeval_X, AlgHom.id_apply]
    · rw [ratio_self, map_one, map_one]
  · apply Polynomial.algHom_ext
    dsimp only [f]
    rw [AlgHom.comp_apply, Polynomial.aeval_X, left, AlgHom.id_apply]

theorem projectiveLinePolynomialChartEquiv_X :
    projectiveLinePolynomialChartEquiv k Polynomial.X = ratio k 1 1 0 :=
  Polynomial.aeval_X (R := k) (ratio k 1 1 0)

/-- The literal standard affine-line chart into the actual Proj scheme. -/
def projectiveLinePolynomialChart :
    (Spec (CommRingCat.of (Polynomial k)) : Scheme) ⟶
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k) : Scheme) :=
  Spec.map (CommRingCat.ofHom (projectiveLinePolynomialChartEquiv k).symm.toRingHom) ≫
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k)
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) (X_mem_one k 1 1) one_pos

instance projectiveLinePolynomialChart_isOpenImmersion :
    IsOpenImmersion (projectiveLinePolynomialChart k) := by
  exact inferInstanceAs (IsOpenImmersion
    (Spec.map (projectiveLinePolynomialChartEquiv k).symm.toRingEquiv.toCommRingCatIso.hom ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X (1 : Fin 2))
        (X_mem_one k 1 1) one_pos))

theorem projectiveLinePolynomialChart_comp_π :
    projectiveLinePolynomialChart k ≫ π k 1 =
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
  let e := (projectiveLinePolynomialChartEquiv k).symm
  have eq : e.toRingHom.comp (algebraMap k _) = algebraMap k (Polynomial k) :=
    RingHom.ext e.commutes
  rw [projectiveLinePolynomialChart, Category.assoc, awayι_comp_π, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, eq]

/-- The Stacks affine line comparison, oriented from rational functions to germs. -/
def polynomialFunctionFieldEquiv :
    RatFunc k ≃ₐ[Polynomial k] (Spec (CommRingCat.of (Polynomial k)) : Scheme).functionField :=
  (affineLineFunctionFieldEquiv k).symm

/-- Restrict to the normalized affine chart to read a rational function. -/
def projectiveLineRatFuncEquiv :
    RatFunc k ≃+*
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k) : Scheme).functionField :=
  ((projectiveLinePolynomialChart k).functionFieldRingEquivOfIsOpenImmersion.trans
    (affineLineFunctionFieldEquiv k).toRingEquiv).symm

theorem projectiveLineRatFuncEquiv_algebraMap (a : k) :
    projectiveLineRatFuncEquiv k (algebraMap k (RatFunc k) a) =
      baseToFunctionField (π k 1) a := by
  let j := projectiveLinePolynomialChart k
  apply (projectiveLineRatFuncEquiv k).symm.injective
  rw [RingEquiv.symm_apply_apply]
  change _ = affineLineFunctionFieldEquiv k
    (j.denseFieldMap j.denseRange_of_isOpenImmersion (baseToFunctionField (π k 1) a))
  rw [Scheme.Hom.functionFieldMap_baseToFunctionField, projectiveLinePolynomialChart_comp_π,
    baseToFunctionField_specMap_algebraMap, AlgEquiv.commutes]
  exact IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k) a

/-- The same function-field coordinate as an equivalence over k. -/
def projectiveLineRatFuncAlgEquiv :
    let : Algebra k
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k) : Scheme).functionField :=
        (baseToFunctionField (π k 1)).toAlgebra
    RatFunc k ≃ₐ[k]
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (1 + 1)) k) : Scheme).functionField := by
  intro functionFieldAlgebra
  exact AlgEquiv.ofCommutes (e := projectiveLineRatFuncEquiv k)
    (projectiveLineRatFuncEquiv_algebraMap k)

end AlgebraicGeometry.ProjSpace
