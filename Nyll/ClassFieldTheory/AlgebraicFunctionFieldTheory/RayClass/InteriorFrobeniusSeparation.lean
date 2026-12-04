/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayPrincipalUnitValues
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Curve
public import Nyll.AlgebraicCurves.Divisors.Modulus.PointSeparation

/-!
# Separation by the original interior arithmetic ray Frobenius

Equality of two original arithmetic ray Frobenius values puts the quotient
of their order-one local families in the actual restricted-product Artin
kernel. The proved kernel theorem supplies a rational function whose divisor
is the difference of the two original point divisors and whose boundary
values are one. The degree comparison for a single possible pole then
separates the points.

All residue degrees are measured over the original finite base field.
The boundary need not split over that field, and its positive modulus
coefficients may be larger than one.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve LocalClassFieldTheory
open scoped BigOperators

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private theorem localRayFactorOrder_single_order_one
    (m : Modulus k K) (p : Place k K) (a : RayLocalFactor m p)
    (ha : localRayFactorOrder m p a = Multiplicative.ofAdd (1 : ℤ))
    (v : Place k K) :
    (localRayFactorOrder m v (localRayToRestrictedProduct m p a v)).toAdd =
      (Finsupp.single p 1 : Divisor k K) v := by
  classical
  by_cases hv : v = p
  · subst v
    simp only [localRayToRestrictedProduct_same, ha, toAdd_ofAdd,
      Finsupp.single_eq_same]
  · simp only [localRayToRestrictedProduct_of_ne m p v a hv, map_one,
      toAdd_one, Finsupp.single_eq_of_ne hv]

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
  [FunctionField k K] [HasPrincipalDivisors k K]

/-- The actual original Artin kernel supplies the principal function
relating two equal interior Frobenius values, including its original
divisor and its residue value at every boundary place. -/
theorem exists_principal_of_arithmeticRayFrobenius_eq
    (m : Modulus k K) (p q : Place k K) (hp : m p = 0) (hq : m q = 0)
    (hfrob : arithmeticRayFrobenius m p hp = arithmeticRayFrobenius m q hq) :
    ∃ x : Kˣ,
      (∀ v : Place k K, v.ord (x : K) =
        (Finsupp.single p 1 - Finsupp.single q 1 : Divisor k K) v) ∧
      ∀ v ∈ m.support, v.HasValue (x : K) 1 := by
  classical
  let ap := (unramifiedLocalRayFactorEquiv m p hp).symm (Multiplicative.ofAdd (1 : ℤ))
  let aq := (unramifiedLocalRayFactorEquiv m q hq).symm (Multiplicative.ofAdd (1 : ℤ))
  have hap : localRayFactorOrder m p ap = Multiplicative.ofAdd (1 : ℤ) :=
    (unramifiedLocalRayFactorEquiv m p hp).apply_symm_apply _
  have haq : localRayFactorOrder m q aq = Multiplicative.ofAdd (1 : ℤ) :=
    (unramifiedLocalRayFactorEquiv m q hq).apply_symm_apply _
  let a := localRayToRestrictedProduct m p ap
  let b := localRayToRestrictedProduct m q aq
  have hab : restrictedProductAbsoluteArtin m a = restrictedProductAbsoluteArtin m b := hfrob
  have hker : a / b ∈ (restrictedProductAbsoluteArtin m).ker := by
    change restrictedProductAbsoluteArtin m (a / b) = 1
    rw [map_div, hab, div_self']
  rw [restrictedProductAbsoluteArtin_ker m] at hker
  obtain ⟨x, hx⟩ := hker
  refine ⟨x, ?_, ?_⟩
  · intro v
    have h := congrArg (fun z : RayRestrictedProduct m =>
      (localRayFactorOrder m v (z v)).toAdd) hx
    change (IdeleGroup.localOrder v (Units.map (algebraMap K v.adicCompletion) x)).toAdd =
      (localRayFactorOrder m v
        (localRayToRestrictedProduct m p ap v / localRayToRestrictedProduct m q aq v)).toAdd at h
    rw [IdeleGroup.localOrder_algebraMap, map_div, toAdd_div,
      localRayFactorOrder_single_order_one m p ap hap v,
      localRayFactorOrder_single_order_one m q aq haq v] at h
    exact h
  · intro v hv
    have hvm : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
    have hvp : v ≠ p := by
      intro h
      exact hvm ((congrArg m h).trans hp)
    have hvq : v ≠ q := by
      intro h
      exact hvm ((congrArg m h).trans hq)
    have hcoord := congrArg (fun z : RayRestrictedProduct m => z v) hx
    change QuotientGroup.mk' (localHigherUnitGroup v (m v))
        (Units.map (algebraMap K v.adicCompletion) x) =
      localRayToRestrictedProduct m p ap v / localRayToRestrictedProduct m q aq v at hcoord
    rw [localRayToRestrictedProduct_of_ne m p v ap hvp,
      localRayToRestrictedProduct_of_ne m q v aq hvq, div_self'] at hcoord
    have hunits : Units.map (algebraMap K v.adicCompletion) x ∈
        localHigherUnitGroup v (m v) :=
      (QuotientGroup.eq_one_iff _).mp hcoord
    exact (completion_mem_localHigherUnitGroup_one_iff_hasValue v x).mp
      (localHigherUnitGroup_antitone v (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hvm)) hunits)

/-- Original interior arithmetic ray Frobenius values separate two places
when the total original residue degree of the boundary exceeds the degree
of the possible pole. No split-boundary or rational-point assumption is used. -/
theorem eq_of_arithmeticRayFrobenius_eq_of_support_degree
    (m : Modulus k K) (p q : Place k K) (hp : m p = 0) (hq : m q = 0)
    (hdegree : (q.deg : ℤ) < ∑ v ∈ m.support, (v.deg : ℤ))
    (hfrob : arithmeticRayFrobenius m p hp = arithmeticRayFrobenius m q hq) : p = q := by
  classical
  have : IsCurveOver k K := FunctionField.isCurveOver k K
  obtain ⟨x, hdiv, hvalue⟩ := exists_principal_of_arithmeticRayFrobenius_eq m p q hp hq hfrob
  have hpoint : 0 ≤ (Finsupp.single p 1 : Divisor k K) :=
    Finsupp.single_nonneg.mpr zero_le_one
  have hbound (v : Place k K) :
      -(Finsupp.single q 1 : Divisor k K) v ≤ v.ord (x : K) := by
    rw [hdiv v]
    change -(Finsupp.single q 1 : Divisor k K) v ≤
      (Finsupp.single p 1 : Divisor k K) v - (Finsupp.single q 1 : Divisor k K) v
    simpa only [Finsupp.zero_apply, zero_sub] using
      sub_le_sub_right (hpoint v) ((Finsupp.single q 1 : Divisor k K) v)
  have hxone : (x : K) = 1 :=
    eq_one_of_single_pole_bound_of_values_degree q m.support hdegree hbound hvalue
  by_contra hpq
  have h := hdiv p
  rw [hxone, Place.ord_one, Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hpq, sub_zero] at h
  exact zero_ne_one h

end FunctionField.RayClass
