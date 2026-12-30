/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Rational.RatFuncWeilReciprocity
public import Nyll.AlgebraicCurves.FunctionFields.NormTrace.WeilReciprocityAlgebraMap
public import Nyll.AlgebraicCurves.FunctionFields.NormTrace.WeilReciprocityAlgebraMapSeparable
public import Nyll.AlgebraicCurves.FunctionFields.Rational.SeparableRationalCoordinate
public import Nyll.AlgebraicCurves.FunctionFields.Rational.RatFuncCoordinateFromAdjoin
public import Nyll.AlgebraicCurves.Places.Degree.IsRationalAlgClosed
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncHasPrincipalDivisors
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic

/-! # Weil reciprocity via powers of separating parameters -/

public section

namespace AlgebraicCurve

namespace Reciprocity

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

/-- A change of rational coordinate making the given function a positive power of X. -/
@[expose] def SeparatingPower (g : F) : Prop :=
  ∃ (_ : Algebra (RatFunc K) F) (_ : IsScalarTower K (RatFunc K) F)
    (_ : FiniteDimensional (RatFunc K) F) (_ : Algebra.IsSeparable (RatFunc K) F)
    (n : ℕ), n ≠ 0 ∧ g = algebraMap (RatFunc K) F RatFunc.X ^ n

variable [IsAlgClosed K] [HasPrincipalDivisors K F]

open AlgebraicCurves.Places.Rational.Proofs.RationalFunctionField_weilReciprocity

omit [IsAlgClosed K] in
private theorem constantValue {f : F} (hf : f ≠ 0) (D : Divisor K F)
    (df : ∀ v, D v = v.ord f) (rat : ∀ v ∈ D.support, Place.IsRational v)
    (c : K) (hc : c ≠ 0) : Divisor.evalFun (algebraMap K F c) D = 1 := by
  obtain ⟨E, de, degree⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  have eq : D = E := Finsupp.ext fun v => (df v).trans (de v).symm
  have sum : ∑ v ∈ D.support, D v = 0 := by
    refine Eq.trans ?_ ((congrArg Divisor.degree eq).trans degree)
    rw [Divisor.degree_eq_sum_support]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(Place.isRational_iff_deg_eq_one v).mp (rat v hv), Nat.cast_one, mul_one]
  simp only [Divisor.evalFun_def, Place.evalAt_algebraMap,
    AlgebraicCurve.RationalFunctionField.zpow_sum_eq_prod hc, sum, zpow_zero]

theorem ofSeparatingPowers
    (supply : ∀ g : F, g ∉ Set.range (algebraMap K F) → SeparatingPower K F g) :
    WeilReciprocity K F := by
  intro f g D E hf hg df dg disjoint rational _
  by_cases constant : g ∈ Set.range (algebraMap K F)
  · obtain ⟨c, rfl⟩ := constant
    have empty : E = 0 := Finsupp.ext fun v => (dg v).trans (Place.ord_algebraMap v c)
    rw [empty, Divisor.evalFun_zero]
    exact (constantValue K F hf D df rational c (by rintro rfl; exact hg (map_zero _))).symm
  obtain ⟨alg, tower, finite, sep, n, hn, rfl⟩ := supply g constant
  let t := algebraMap (RatFunc K) F RatFunc.X
  have ht : t ≠ 0 := (map_ne_zero_iff _ (algebraMap (RatFunc K) F).injective).mpr RatFunc.X_ne_zero
  obtain ⟨A, da, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) t ht
  have order (v : Place K F) : v.ord (t ^ n) = (n : ℤ) * v.ord t := by
    rw [← zpow_natCast, Place.ord_zpow]
  have power : E = (n : ℤ) • A := by
    ext v
    exact (dg v).trans ((order v).trans (by rw [smul_apply, smul_eq_mul, da]))
  have apart (v : Place K F) : v.ord f = 0 ∨ v.ord t = 0 :=
    (disjoint v).imp_right fun h =>
      (mul_eq_zero.mp ((order v).symm.trans h)).resolve_left (Int.natCast_ne_zero.mpr hn)
  have regular (v : Place K F) (hv : v ∈ D.support) : v.ord t = 0 :=
    (apart v).resolve_left fun h => Finsupp.mem_support_iff.mp hv ((df v).trans h)
  have : HasPrincipalDivisors K (RatFunc K) := RationalFunctionField.hasPrincipalDivisors K
  have simple := weilReciprocity_algebraMap_of_isSeparable
    (RationalFunctionField.weilReciprocity K) hf RatFunc.X_ne_zero D A df da apart rational
    (fun v => (Place.isRational_iff_deg_eq_one v).mpr
      (RationalFunctionField.deg_eq_one_of_isAlgClosed K v))
    (fun _ _ w _ => Place.isRational_of_isAlgClosed w)
  change Divisor.evalFun f E = Divisor.evalFun (t ^ n) D
  rw [power, Divisor.evalFun_zsmul_divisor, ← zpow_natCast t n,
    Divisor.evalFun_zpow_left_of_ord_eq_zero ht _ rational regular, simple]

end Reciprocity

theorem weilReciprocity (K F : Type*) [Field K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  [FiniteDimensional (RatFunc K) F] [HasPrincipalDivisors K F] : WeilReciprocity K F := by
  apply Reciprocity.ofSeparatingPowers
  intro g nonconstant
  obtain ⟨φ, image⟩ := FunctionField.exists_ratFuncAlgHom_apply_X_eq nonconstant
  have finite := FunctionField.finite_of_ratFuncAlgHom φ
  let alg := φ.toRingHom.toAlgebra
  have : CharZero (RatFunc K) :=
    charZero_of_injective_algebraMap (algebraMap K (RatFunc K)).injective
  refine ⟨alg, IsScalarTower.of_algHom φ, finite, ?_, 1, one_ne_zero, ?_⟩
  · exact @Algebra.IsAlgebraic.isSeparable_of_perfectField (RatFunc K) F _ _ alg
      (@Algebra.IsAlgebraic.of_finite (RatFunc K) F _ _ _ alg finite) _
  · rw [pow_one]
    exact image.symm

end AlgebraicCurve
