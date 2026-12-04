/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.DivisorArtinConstantPullback
public import Nyll.JacobianVarieties.Generalized.DivisorClassPointScalarPullback

/-! # Artin reciprocity on generalized Jacobian points -/

public section

noncomputable section

universe u v

open AlgebraicGeometry AlgebraicGeometry.GeneralizedJacobian AlgebraicGeometry.SmoothProperCurve
open CategoryTheory FunctionField.RayClass LocalClassFieldTheory
open scoped CategoryTheory.MonObj

namespace AlgebraicCurve.CurveModel

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

variable {k : Type u} {K : Type v} [Field k] [Finite k] [Field K] [Algebra k K]
    [IsCurveOver k K] [Algebra.EssFiniteType k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (M : CurveModel k K) [GeometricallyIntegral M.toBase]
    {d : ℕ} (D : RelEffCartierDiv M.toBase d (𝟙 (Spec (.of k))))
    (m : Modulus k K) (hD : M.functionFieldModulus D = m)

private def modulusDegreeZeroCongr {m n : Modulus k K} (h : m = n) :
    m.ClassGroupZero ≃+ n.ClassGroupZero := by
  subst n
  exact AddEquiv.refl _

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
private theorem finite_extension_of_transcendental_curve_parameter :
    ∃ x : K, Transcendental k x ∧
      FiniteDimensional (IntermediateField.adjoin k ({x} : Set K)) K := by
  obtain ⟨x, hx, hfinite, -⟩ :=
    isCurveOver_iff_exists_transcendental_finiteDimensional.mp
      (inferInstance : IsCurveOver k K)
  exact ⟨x, hx, hfinite⟩

include M in
omit [IsCurveOver k K] [Algebra.EssFiniteType k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
/-- A geometrically integral curve over a finite field has full constants. -/
theorem constantsAreBase_of_geometricallyIntegral : ConstantsAreBase k K := by
  let Λ := AlgebraicClosure k
  obtain ⟨KΛ, _, _, _, _, MΛ, eΛ, heΛ⟩ :=
    exists_curveModel_iso_pullback_of_isAlgClosed k M.toBase Λ (specMap k Λ)
  exact M.constantsAreBase_of_constantModel MΛ eΛ heΛ

omit [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
/-- Every rational point of the generalized Jacobian has a degree-zero
divisor representative away from the original modulus. -/
theorem divisorClassPoint_mkZero_surjective (hC : ConstantsAreBase k K) :
    Function.Surjective (fun A : (M.functionFieldModulus D).divAwayZero =>
      M.divisorClassPoint D ((M.functionFieldModulus D).mkZero A)) := by
  let e := M.divisorClassPointEquivOfFiniteConstants
    finite_extension_of_transcendental_curve_parameter hC D
  intro x
  obtain ⟨C, hC'⟩ := e.surjective (Additive.ofMul x)
  obtain ⟨A, hA⟩ := QuotientAddGroup.mk'_surjective _ C
  refine ⟨A, ?_⟩
  change M.divisorClassPoint D ((M.functionFieldModulus D).mkZero A) = x
  rw [M.divisorClassPoint_eq_equivOfFiniteConstants D
    finite_extension_of_transcendental_curve_parameter hC]
  exact congrArg Additive.toMul ((congrArg e hA).trans hC')

/-- Artin reciprocity on the rational points of the generalized Jacobian,
in the ray quotient of the same modulus. -/
def jacobianPointRayArtinEquiv (hC : ConstantsAreBase k K) :
    (Over.mk (𝟙 (Spec (.of k))) ⟶ (groupScheme M.toBase D).X) ≃*
      (rayAbelianDegree m).ker := by
  let e := M.divisorClassPointEquivOfFiniteConstants
    finite_extension_of_transcendental_curve_parameter hC D
  exact ((e.symm.trans (modulusDegreeZeroCongr hD)).toMultiplicative).trans
    (divisorClassZeroArtinEquiv m)

/-- On divisor-class coordinates, the point equivalence is the degree-zero
Artin equivalence for that modulus. -/
theorem jacobianPointRayArtinEquiv_divisorClassPoint (hC : ConstantsAreBase k K)
    (A : (M.functionFieldModulus D).ClassGroupZero) :
    (M.jacobianPointRayArtinEquiv D (M.functionFieldModulus D) rfl hC
      (M.divisorClassPoint D A)).val =
      (divisorClassZeroArtinEquiv (M.functionFieldModulus D) (Multiplicative.ofAdd A)).val := by
  rw [M.divisorClassPoint_eq_equivOfFiniteConstants D
    finite_extension_of_transcendental_curve_parameter hC]
  let e := M.divisorClassPointEquivOfFiniteConstants
    finite_extension_of_transcendental_curve_parameter hC D
  change (divisorClassZeroArtinEquiv (M.functionFieldModulus D)
    (Multiplicative.ofAdd (e.symm (e A)))).val = _
  rw [e.symm_apply_apply]

/-- The native Artin value of a Jacobian point represented by a divisor
is the original Artin value of that divisor. -/
theorem jacobianPointRayArtinEquiv_mkZero (hC : ConstantsAreBase k K)
    (A : (M.functionFieldModulus D).divAwayZero) :
    (M.jacobianPointRayArtinEquiv D m hD hC
      (M.divisorClassPoint D ((M.functionFieldModulus D).mkZero A))).val =
      Additive.toMul (divisorAwayArtin m ⟨A.val, hD ▸ A.property.1⟩) := by
  subst m
  rw [M.jacobianPointRayArtinEquiv_divisorClassPoint D hC]
  exact divisorClassZeroArtinEquiv_mkZero _ A

/-- The point of the generalized Jacobian represented by the Abel divisor
of two rational places maps to the difference of their arithmetic Frobenius elements. -/
theorem jacobianPointRayArtinEquiv_classAbel (hC : ConstantsAreBase k K)
    (b p : Place k K)
    (hb : M.functionFieldModulus D b = 0) (hp : M.functionFieldModulus D p = 0)
    (hbdeg : b.deg = 1) (hpdeg : p.deg = 1) :
    (M.jacobianPointRayArtinEquiv D m hD hC
      (M.divisorClassPoint D ((M.functionFieldModulus D).classAbel b hb hbdeg p))).val =
      arithmeticRayFrobenius m p (hD ▸ hp) / arithmeticRayFrobenius m b (hD ▸ hb) := by
  subst m
  rw [M.jacobianPointRayArtinEquiv_divisorClassPoint D hC]
  exact divisorClassZeroArtinEquiv_abel _ p b hp hb hpdeg hbdeg

/-- The actual Abel–Jacobi morphism on rational interior points has Artin
value equal to the difference of the corresponding Frobenius elements. -/
theorem jacobianPointRayArtinEquiv_modulusAbelMap (hC : ConstantsAreBase k K)
    (b p : Over.mk (𝟙 (Spec (.of k))) ⟶
      Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ M.toBase)) :
    (M.jacobianPointRayArtinEquiv D m hD hC (p ≫ modulusAbelMap M.toBase D b)).val =
      arithmeticRayFrobenius m (M.modulusPlace D p)
        (hD ▸ M.functionFieldModulus_modulusPlace_eq_zero D p) /
      arithmeticRayFrobenius m (M.modulusPlace D b)
        (hD ▸ M.functionFieldModulus_modulusPlace_eq_zero D b) := by
  rw [← M.divisorClassPoint_abel D b p]
  exact M.jacobianPointRayArtinEquiv_classAbel D m hD hC
    (M.modulusPlace D b) (M.modulusPlace D p)
    (M.functionFieldModulus_modulusPlace_eq_zero D b)
    (M.functionFieldModulus_modulusPlace_eq_zero D p)
    (M.modulusPlace_deg_eq_one D b) (M.modulusPlace_deg_eq_one D p)

section Conorm

variable {l : Type u} {L : Type v} [Field l] [Finite l] [Field L] [Algebra l L]
    [IsCurveOver l L] [Algebra.EssFiniteType l L]
    [Algebra (RatFunc l) L] [IsScalarTower l (RatFunc l) L] [FunctionField l L]
    (N : CurveModel l L) [GeometricallyIntegral N.toBase]
    {e : ℕ} (D' : RelEffCartierDiv N.toBase e (𝟙 (Spec (.of l))))
    (n : Modulus l L) (hD' : N.functionFieldModulus D' = n)

/-- A point represented by the conorm of a divisor has its transferred
Artin value whenever the divisor Artin maps commute with conorm. -/
theorem jacobianPointRayArtinEquiv_transfer_of_conorm
    (hC : ConstantsAreBase k K) (hC' : ConstantsAreBase l L)
    (T : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) →
      (localAbsoluteAbelianProfinite L ⧸ artinRaySubgroup n))
    (P : Divisor k K → Divisor l L)
    (hT : ∀ (A : m.divAway) (B : n.divAway), B.val = P A.val →
      T (Additive.toMul (divisorAwayArtin m A)) = Additive.toMul (divisorAwayArtin n B))
    (A : (M.functionFieldModulus D).divAwayZero)
    (B : (N.functionFieldModulus D').divAwayZero) (hB : B.val = P A.val) :
    T (M.jacobianPointRayArtinEquiv D m hD hC
        (M.divisorClassPoint D ((M.functionFieldModulus D).mkZero A))).val =
      (N.jacobianPointRayArtinEquiv D' n hD' hC'
        (N.divisorClassPoint D' ((N.functionFieldModulus D').mkZero B))).val := by
  rw [M.jacobianPointRayArtinEquiv_mkZero D m hD hC A,
    N.jacobianPointRayArtinEquiv_mkZero D' n hD' hC' B]
  exact hT ⟨A.val, hD ▸ A.property.1⟩ ⟨B.val, hD' ▸ B.property.1⟩ hB

end Conorm

end AlgebraicCurve.CurveModel
