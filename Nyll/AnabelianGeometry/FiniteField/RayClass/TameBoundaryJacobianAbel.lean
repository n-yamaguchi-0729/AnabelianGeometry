/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.TameGeneralizedJacobianKernel
public import Nyll.AnabelianGeometry.FiniteField.RayClass.GeneralizedJacobianRayArtin
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.RationalPointFrobenius
public import Nyll.EtaleFundamentalGroups.Inertia.CurveModelSourcePlaceComparison

/-! # The reduced tame boundary Abel–Jacobi map and rational-point Frobenius -/

@[expose] public section

noncomputable section

universe u

open AlgebraicCurve AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.GeneralizedJacobian CategoryTheory TopologicalSpace
open FunctionField.RayClass LocalClassFieldTheory
open scoped CategoryTheory.MonObj

namespace EtaleFundamentalGroups.Tame

attribute [local instance] AlgebraicGeometry.FiniteEtale.genericPoint_isDominant
  AlgebraicGeometry.Scheme.Hom.isDominant_of_isOpenImmersion Inertia.smoothOpenCurve

variable {k : Type u} [Field k] {C U : Scheme.{u}}
  [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]

local notation "F" => U.functionField
local notation "m" => Inertia.openSourceBoundaryModulus c j

variable {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (.of k))))


local notation "V" => modulusComplement (modulusCurveMap D)

variable (P : {P : Spec (.of k) ⟶ U // P ≫ (j ≫ c) = 𝟙 _})

/-- The compactification model and the original open use the same places. -/
theorem boundaryCurveModel_placeEquiv_eq :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).placeEquiv = Inertia.openSourcePlaceEquiv c j := by
  intro coefficient
  let M := boundaryCurveModel c j
  let p : Spec (.of F) ⟶ C := U.fromSpecStalk (genericPoint U) ≫ j
  let hp : p ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F)) :=
    (Category.assoc _ j c).trans (fromSpecStalk_genericPoint_comp_base (j ≫ c))
  apply Equiv.ext
  intro x
  exact @Inertia.curveModel_placeOfPoint_eq_closedPointSourcePlace k F
    (inferInstanceAs (Field k)) (inferInstanceAs (Field F)) coefficient M p
    (inferInstanceAs (IsDominant p)) (inferInstanceAs (IsPreimmersion p))
    hp (CurveModel.ofGenericFieldSource_generic c p hp) x

/-- Each original rational interior point belongs to the complement of the
Cartier presentation of the same tame boundary. -/
def tameBoundaryComplementPoint
    (hD : let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
      (boundaryCurveModel c j).functionFieldModulus D = m) :
    Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ c) := by
  let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
  let x := (Inertia.rationalPointEquivDegreeOneClosedPoint (j ≫ c) P).val
  let y := Inertia.openClosedPoint c j x
  have hz : m (Inertia.openSourcePlaceEquiv c j y) = 0 := by
    rw [Inertia.openSourcePlaceEquiv_openClosedPoint]
    exact (Inertia.openSourceBoundaryModulus_eq_zero_iff c j _).mpr
      (Inertia.closedPointPlace_not_mem_openSourceBoundary c j x)
  have hy : y.val ∈ V := by
    change y.val ∉ (modulusCurveIdeal D).support
    have hval : (boundaryCurveModel c j).placeEquiv.symm
        (Inertia.openSourcePlaceEquiv c j y) = y := by
      rw [boundaryCurveModel_placeEquiv_eq]
      exact (Inertia.openSourcePlaceEquiv c j).symm_apply_apply y
    rw [← hval]
    apply ((boundaryCurveModel c j).cartierModulus_eq_zero_iff
      (modulusCurveIdeal D) (modulusCurveIdeal_isInvertible D) _).mp
    exact (congrArg
      (fun n : AlgebraicCurve.Modulus k F => n (Inertia.openSourcePlaceEquiv c j y)) hD).trans hz
  have hP : Set.range (P.val ≫ j) ⊆ Set.range (modulusComplement (modulusCurveMap D)).ι := by
    rintro _ ⟨a, rfl⟩
    have ha : a = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    subst a
    exact ⟨⟨y.val, hy⟩, rfl⟩
  let i := (modulusComplement (modulusCurveMap D)).ι
  let f := IsOpenImmersion.lift i (P.val ≫ j) hP
  have hf : f ≫ i = P.val ≫ j := IsOpenImmersion.lift_fac i _ hP
  refine Over.homMk f ?_
  change f ≫ (i ≫ c) = 𝟙 _
  exact (Category.assoc f i c).symm.trans
    ((congrArg (· ≫ c) hf).trans ((Category.assoc P.val j c).trans P.property))

/-- Under the identification with the modulus complement the rational point
has the same original section of the compactification. -/
theorem tameBoundaryComplementPoint_comp
    (hD : let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
      (boundaryCurveModel c j).functionFieldModulus D = m) :
    (tameBoundaryComplementPoint c j D P hD).left ≫
      (modulusComplement (modulusCurveMap D)).ι = P.val ≫ j :=
  IsOpenImmersion.lift_fac _ _ _

/-- The modulus place is the original degree-one interior place. -/
theorem tameBoundaryComplementPoint_modulusPlace
    (hD : let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
      (boundaryCurveModel c j).functionFieldModulus D = m) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    (boundaryCurveModel c j).modulusPlace D (tameBoundaryComplementPoint c j D P hD) =
      (Inertia.rationalPointEquivDegreeOneInteriorPlace c j P).val := by
  intro coefficient
  let x := (Inertia.rationalPointEquivDegreeOneClosedPoint (j ≫ c) P).val
  let y : closedPoints C := Inertia.openClosedPoint c j x
  have h : (boundaryCurveModel c j).modulusClosedPoint D
      (tameBoundaryComplementPoint c j D P hD) = y := by
    apply Subtype.ext
    exact congrArg (fun f : Spec (.of k) ⟶ C => f (IsLocalRing.closedPoint k))
      (tameBoundaryComplementPoint_comp c j D P hD)
  change (boundaryCurveModel c j).placeEquiv
    ((boundaryCurveModel c j).modulusClosedPoint D (tameBoundaryComplementPoint c j D P hD)) =
      (Inertia.rationalPointEquivDegreeOneInteriorPlace c j P).val
  calc
    _ = (boundaryCurveModel c j).placeEquiv y :=
      congrArg (boundaryCurveModel c j).placeEquiv h
    _ = Inertia.openSourcePlaceEquiv c j y :=
      congrArg (fun e : closedPoints C ≃ Place k F => e y)
        (boundaryCurveModel_placeEquiv_eq c j)
    _ = Inertia.closedPointPlace (j ≫ c) x :=
      Inertia.openSourcePlaceEquiv_openClosedPoint c j x
    _ = _ := (Inertia.rationalPointEquivDegreeOneInteriorPlace_apply_val c j P).symm

section Artin

variable [Finite k] [GeometricallyIntegral c]

local notation "g" => (U.fromSpecStalk (genericPoint U) ≫ j)
local notation "hg" =>
  Eq.trans (Category.assoc _ j c) (fromSpecStalk_genericPoint_comp_base (j ≫ c))

/-- Artin reciprocity identifies the original generalized Jacobian points
with the degree-zero subgroup of the native tame ray quotient. -/
def tameBoundaryJacobianRayEquiv
    (hD : let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
      (boundaryCurveModel c j).functionFieldModulus D = m) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
      (Over.mk (𝟙 (Spec (.of k))) ⟶ (groupScheme c D).X) ≃* (rayAbelianDegree m).ker := by
  intro coefficient rational tower functionField principal
  let M := boundaryCurveModel c j
  let _ : IsCurveOver k F := CurveModel.genericFieldSource_isCurveOver c g hg
  let _ : Algebra.EssFiniteType k F := CurveModel.genericFieldSource_essFiniteType c g hg
  let _ : GeometricallyIntegral M.toBase := inferInstanceAs (GeometricallyIntegral c)
  exact M.jacobianPointRayArtinEquiv D m hD M.constantsAreBase_of_geometricallyIntegral

omit [GeometricallyIntegral c] in
/-- The Frobenius of the lifted rational point is the original rational-point
ray Frobenius. -/
theorem arithmeticRayFrobenius_tameBoundaryComplementPoint
    (hD : let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
      (boundaryCurveModel c j).functionFieldModulus D = m) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
      arithmeticRayFrobenius m
        ((boundaryCurveModel c j).modulusPlace D (tameBoundaryComplementPoint c j D P hD))
        (hD ▸ (boundaryCurveModel c j).functionFieldModulus_modulusPlace_eq_zero D
          (tameBoundaryComplementPoint c j D P hD)) = rationalPointRayFrobenius c j P := by
  intro coefficient rational tower functionField principal
  let X := {v : Place k F // m v = 0}
  let M := boundaryCurveModel c j
  let p := tameBoundaryComplementPoint c j D P hD
  let v : X := ⟨M.modulusPlace D p, hD ▸ M.functionFieldModulus_modulusPlace_eq_zero D p⟩
  let w : X := ⟨(Inertia.rationalPointEquivDegreeOneInteriorPlace c j P).val,
    (Inertia.rationalPointEquivDegreeOneInteriorPlace c j P).property.1⟩
  let e (a : X) := arithmeticRayFrobenius m a.val a.property
  change e v = e w
  have h : v = w := Subtype.ext (tameBoundaryComplementPoint_modulusPlace c j D P hD)
  exact congrArg e h

/-- The original rational-point Frobenius formula for the actual Abel–Jacobi
map of the reduced tame boundary. -/
theorem tameBoundaryJacobianRayEquiv_abel
    (hD : let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
      (boundaryCurveModel c j).functionFieldModulus D = m)
    (b p : {P : Spec (.of k) ⟶ U // P ≫ (j ≫ c) = 𝟙 _}) :
    let _ : Algebra k F := (baseToFunctionField (j ≫ c)).toAlgebra
    ∀ [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    (tameBoundaryJacobianRayEquiv c j D hD
      (tameBoundaryComplementPoint c j D p hD ≫
        modulusAbelMap c D (tameBoundaryComplementPoint c j D b hD))).val =
      rationalPointRayFrobenius c j p / rationalPointRayFrobenius c j b := by
  intro coefficient rational tower functionField principal
  let M := boundaryCurveModel c j
  let _ : IsCurveOver k F := CurveModel.genericFieldSource_isCurveOver c g hg
  let _ : Algebra.EssFiniteType k F := CurveModel.genericFieldSource_essFiniteType c g hg
  let _ : GeometricallyIntegral M.toBase := inferInstanceAs (GeometricallyIntegral c)
  exact (M.jacobianPointRayArtinEquiv_modulusAbelMap D m hD
    M.constantsAreBase_of_geometricallyIntegral (tameBoundaryComplementPoint c j D b hD)
      (tameBoundaryComplementPoint c j D p hD)).trans
        (congrArg₂ (· / ·) (arithmeticRayFrobenius_tameBoundaryComplementPoint c j D p hD)
          (arithmeticRayFrobenius_tameBoundaryComplementPoint c j D b hD))

end Artin

end EtaleFundamentalGroups.Tame
