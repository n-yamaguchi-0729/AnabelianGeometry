/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Tame.RayClass
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.EtaleFundamentalGroups.Inertia.OpenSourceArithmeticDegree
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FiniteArithmeticBasePoint
public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayDegreeZeroArtin
public import Nyll.AlgebraicCurves.Models.Construction.CurveIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparatingRationalPresentation

/-! # Geometric elements in the arithmetic tame abelianization -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame ProCGroups.Abelian
open FunctionField.RayClass

namespace AnabelianGeometry.FiniteField

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

variable {k : Type u} [Field k] [Finite k]
    (κ : Type u) [Field κ] [Algebra k κ] [IsSepClosure k κ] [IsAlgClosed κ]
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (j : U ⟶ X) [IsOpenImmersion j] [GeometricallyIntegral (j ≫ c)]

local notation "F" => U.functionField
local notation "Ω" => SeparableClosure U.functionField
local notation "η" => U.genericExtensionMorphism Ω

local notation "Ab" => TopologicalAbelianization.mk

/-- At a geometric generic point every geometric element has finite
order in the arithmetic tame abelianization. The finite group is the
degree-zero subgroup of the original reduced ray class group. -/
theorem tame_abelian_isOfFinOrder_generic (g : π₁ᵉᵗ(η))
    (hg : arithmeticFundamentalGroupHom k κ (j ≫ c) η g = 1) :
    IsOfFinOrder (Ab _ (tameProjection c j η g)) := by
  let : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
  have : SmoothOfRelativeDimension 1 (j ≫ c) := smoothOfRelativeDimension_comp 0 1 j c
  have : IsNormalIntegral U := Smooth.isNormalIntegral_of_isIntegral (j ≫ c)
  have hcurve : IsCurveOver k F := isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
    (j ≫ c) (RingEquiv.refl _) (fun _ ↦ rfl)
  have : Algebra.EssFiniteType k F := essFiniteType_functionField (j ≫ c)
  obtain ⟨a, t, hF, _⟩ := IsCurveOver.exists_separating_ratFunc_algebra (K := k) («F» := F)
  let : Algebra (RatFunc k) F := a
  have : IsScalarTower k (RatFunc k) F := t
  have : FunctionField k F := hF
  have : HasPrincipalDivisors k F := hcurve.toHasPrincipalDivisors
  let : Algebra k Ω := ((algebraMap F Ω).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let m := Inertia.openSourceBoundaryModulus c j
  let e := tameRayEquiv c j
  let y := Ab _ (tameProjection c j η g)
  have hf : Finite (degree m).ker := finite_degreeZero m
  have : Finite (rayAbelianDegree m).ker :=
    Finite.of_surjective _ (rayClassDegreeZeroArtinEquiv m).surjective
  have hy : rayAbelianDegree m (e y) = 1 := by
    change tameArithmeticDegree c j (tameProjection c j η g) = 1
    rw [tameArithmeticDegree_projection]
    exact (Inertia.canonicalSourceArithmeticDegree_ker_commonClosure k κ (j ≫ c)).ge hg
  have ho : IsOfFinOrder (e y) :=
    (rayAbelianDegree m).ker.subtype.isOfFinOrder
      (isOfFinOrder_of_finite (⟨e y, hy⟩ : (rayAbelianDegree m).ker))
  have hy' : IsOfFinOrder (e.symm (e y)) := e.symm.toMulEquiv.toMonoidHom.isOfFinOrder ho
  rw [e.symm_apply_apply] at hy'
  exact hy'

/-- Geometric elements have finite order after passage to the tame
arithmetic abelianization at any chosen geometric point. -/
theorem tame_abelian_isOfFinOrder
    {K : Type u} [Field K] [IsSepClosed K] (x : Spec (.of K) ⟶ U)
    (g : π₁ᵉᵗ(x)) (hg : arithmeticFundamentalGroupHom k κ (j ≫ c) x g = 1) :
    IsOfFinOrder (Ab _ (tameProjection c j x g)) := by
  let s := (nonempty_fiber_iso η x).some
  let e := fundamentalGroupIsoOfFiberIso η x s
  obtain ⟨a, rfl⟩ := e.surjective g
  have ha : arithmeticFundamentalGroupHom k κ (j ≫ c) η a = 1 :=
    (arithmeticFundamentalGroupHom_fiberIso k κ (j ≫ c) η x s a).symm.trans hg
  have he := (TopologicalAbelianization.congr
    (tameBasepointChange c j s)).toMulEquiv.toMonoidHom.isOfFinOrder
      (tame_abelian_isOfFinOrder_generic κ c j a ha)
  change IsOfFinOrder (Ab _ (tameBasepointChange c j s (tameProjection c j η a))) at he
  rw [tameBasepointChange_projection] at he
  exact he

end AnabelianGeometry.FiniteField
