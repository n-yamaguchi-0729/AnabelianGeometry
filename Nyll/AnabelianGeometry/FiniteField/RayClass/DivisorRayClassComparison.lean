/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Modulus.ModulusMultiplicativeJets
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Completion.Approximation
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Degree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HigherUnitBaseChange
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.PrincipalRayKernel
public import Nyll.JacobianVarieties.Generalized.DivisorDegree

/-! # Comparison of divisors and ideles with the same modulus -/

@[expose] public section

noncomputable section

open AlgebraicCurve
open scoped WithZero

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Ideles already satisfying the prescribed unit conditions at the boundary.
Outside the boundary their local orders are unrestricted. -/
def boundaryCongruenceIdeles (m : Modulus k K) : Subgroup (IdeleGroup k K) where
  carrier := {a | ∀ v, m v ≠ 0 → a v ∈ localHigherUnitGroup v (m v)}
  one_mem' v _ := (localHigherUnitGroup v (m v)).one_mem
  mul_mem' ha hb v hv := (localHigherUnitGroup v (m v)).mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv := (localHigherUnitGroup v (m v)).inv_mem (ha v hv)

/-- The divisor of an idele satisfying the boundary conditions avoids the modulus. -/
def boundaryCongruenceDivisor (m : Modulus k K) :
    boundaryCongruenceIdeles m →* Multiplicative m.divAway :=
  (((IdeleGroup.divisor (k := k) (K := K)).comp
      (boundaryCongruenceIdeles m).subtype)).codRestrict
    (show Subgroup (Multiplicative (Divisor k K)) from m.divAway.toSubgroup) (by
      intro a v hv
      change (IdeleGroup.divisor a.val).toAdd v = 0
      rw [IdeleGroup.divisor_apply]
      exact (IdeleGroup.localOrder_eq_zero_iff v _).mpr
        (localHigherUnitGroup_le_localUnits v (m v) (a.property v hv)))

theorem boundaryCongruenceDivisor_surjective (m : Modulus k K) :
    Function.Surjective (boundaryCongruenceDivisor m) := by
  classical
  intro D
  let vector (v : Place k K) := if m v = 0 then
    RestrictedProduct.DiscreteValuation.chosenLocalOrderSection v.adicCompletion
      (v.heightOneSpectrum.valuedAdicCompletion_surjective K) (D.toAdd.val v)
    else 1
  have horder (v : Place k K) : (IdeleGroup.localOrder v (vector v)).toAdd = D.toAdd.val v := by
    by_cases h : m v = 0
    · simp only [vector, ite_eq_left h,
        RestrictedProduct.DiscreteValuation.localOrder_chosenLocalOrderSection]
    · simp only [vector, ite_eq_right h, map_one, toAdd_one, D.toAdd.property v h]
  let a : IdeleGroup k K := ⟨vector, by
    filter_upwards [D.toAdd.val.support.eventually_cofinite_notMem] with v hv
    apply (IdeleGroup.localOrder_eq_zero_iff v _).mp
    rw [horder]
    exact Finsupp.notMem_support_iff.mp hv⟩
  have ha : a ∈ boundaryCongruenceIdeles m := by
    intro v hv
    change vector v ∈ localHigherUnitGroup v (m v)
    simp only [vector, ite_eq_right hv, Subgroup.one_mem]
  refine ⟨⟨a, ha⟩, ?_⟩
  apply Multiplicative.ext
  apply Subtype.ext
  exact Finsupp.ext horder

/-- At a positive depth, the rational and completed congruences agree. -/
theorem principalIdele_mem_localHigherUnitGroup_iff
    (v : Place k K) {n : ℕ} (hn : n ≠ 0) (x : Kˣ) :
    Units.map (algebraMap K v.adicCompletion) x ∈ localHigherUnitGroup v n ↔
      v.CongruentOne n (x : K) := by
  rw [localHigherUnitGroup_iff_valuation_sub_one_le v _ (Nat.pos_of_ne_zero hn),
    v.congruentOne_iff_adicValuation_sub_one_le hn]
  change Valued.v (algebraMap K v.adicCompletion (x : K) - 1) ≤ _ ↔ _
  rw [← map_one (algebraMap K v.adicCompletion), ← map_sub,
    valued_algebraMap_adicCompletion, Place.adicValuation]

variable [HasPrincipalDivisors k K]

/-- The quotient map from ideles to the ray class group. -/
def ideleToRayClass (m : Modulus k K) : IdeleGroup k K →* RayClassGroup m :=
  (QuotientGroup.mk' (rayClassSubgroup m)).comp IdeleClassGroup.mk

theorem ideleToRayClass_principal (m : Modulus k K) (x : Kˣ) :
    ideleToRayClass m (IdeleGroup.principalIdele k K x) = 1 := by
  change (QuotientGroup.mk' (rayClassSubgroup m))
    (IdeleClassGroup.mk (IdeleGroup.principalIdele k K x)) = 1
  rw [show IdeleClassGroup.mk (IdeleGroup.principalIdele k K x) = 1 from
    (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩, map_one]

theorem ideleToRayClass_eq_one_iff (m : Modulus k K) (a : IdeleGroup k K) :
    ideleToRayClass m a = 1 ↔
      ∃ x : Kˣ, a / IdeleGroup.principalIdele k K x ∈ congruenceSubgroup m := by
  constructor
  · intro ha
    have h : QuotientGroup.mk a ∈ (localToRayClass m).ker := ha
    rw [localToRayClass_ker] at h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, QuotientGroup.eq_iff_div_mem.mp hx.symm⟩
  · rintro ⟨x, hx⟩
    have h : ideleToRayClass m (a / IdeleGroup.principalIdele k K x) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨_, hx, rfl⟩
    rwa [map_div, ideleToRayClass_principal, div_one] at h

/-- On boundary-congruent ideles, triviality in the ray class group is
equivalent to the divisor being principal with the prescribed modulus. -/
theorem boundaryCongruence_rayClass_eq_one_iff (m : Modulus k K)
    (a : boundaryCongruenceIdeles m) :
    ideleToRayClass m a.val = 1 ↔ (boundaryCongruenceDivisor m a).toAdd.val ∈ m.principal := by
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := (ideleToRayClass_eq_one_iff m a.val).mp ha
    refine ⟨(x : K), ⟨x.ne_zero, ?_⟩, ?_⟩
    · intro v hv
      apply (principalIdele_mem_localHigherUnitGroup_iff v hv x).mp
      have h := (localHigherUnitGroup v (m v)).div_mem (a.property v hv) (hx v)
      change a.val v / (a.val v / (IdeleGroup.principalIdele k K x) v) ∈ _ at h
      rw [div_div_cancel] at h
      exact h
    · intro v
      have hz := (IdeleGroup.divisor_eq_one_iff _).mpr
        (congruenceSubgroup_le_integralSubgroup m hx)
      rw [map_div, div_eq_one] at hz
      change (IdeleGroup.divisor a.val).toAdd v = _
      rw [hz, IdeleGroup.divisor_principalIdele_apply]
  · rintro ⟨f, hf, hD⟩
    let x := Units.mk0 f hf.ne_zero
    apply (ideleToRayClass_eq_one_iff m a.val).mpr
    refine ⟨x, fun v => ?_⟩
    by_cases hv : m v = 0
    · rw [hv, localHigherUnitGroup_zero]
      apply (IdeleGroup.divisor_eq_one_iff _).mp _ v
      rw [map_div, div_eq_one]
      apply Multiplicative.ext
      ext w
      exact (hD w).trans (IdeleGroup.divisor_principalIdele_apply x w).symm
    · exact (localHigherUnitGroup v (m v)).div_mem (a.property v hv)
        ((principalIdele_mem_localHigherUnitGroup_iff v hv x).mpr (hf.2 v hv))

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

/-- Weak approximation makes every ray class representable by a
boundary-congruent idele. -/
theorem boundaryCongruence_rayClass_surjective (m : Modulus k K) :
    Function.Surjective ((ideleToRayClass m).comp (boundaryCongruenceIdeles m).subtype) := by
  classical
  intro r
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (rayClassSubgroup m) r
  obtain ⟨a, rfl⟩ := IdeleClassGroup.mk_surjective c
  let U (v : m.support) : Set v.val.adicCompletionˣ :=
    (fun x => a v.val / x) ⁻¹' (localHigherUnitGroup v.val (m v.val) : Set _)
  have hU : IsOpen (Set.univ.pi U) :=
    isOpen_set_pi Set.finite_univ fun v _ =>
      (isOpen_localHigherUnitGroup v.val (m v.val)).preimage
        (by
          simp only [div_eq_mul_inv]
          exact Continuous.mul (show Continuous (fun _ : v.val.adicCompletionˣ => a v.val)
            from continuous_const) continuous_inv)
  have haU : (fun v : m.support => a v.val) ∈ Set.univ.pi U := by
    intro v _
    change a v.val / a v.val ∈ localHigherUnitGroup v.val (m v.val)
    rw [div_self']
    exact Subgroup.one_mem _
  obtain ⟨x, hx⟩ :=
    (denseRange_pi_placeCompletionUnits Subtype.val Subtype.val_injective).exists_mem_open
      hU ⟨_, haU⟩
  have hb : a / IdeleGroup.principalIdele k K x ∈ boundaryCongruenceIdeles m :=
    fun v hv => hx ⟨v, Finsupp.mem_support_iff.mpr hv⟩ (Set.mem_univ _)
  refine ⟨⟨_, hb⟩, ?_⟩
  change ideleToRayClass m (a / IdeleGroup.principalIdele k K x) = ideleToRayClass m a
  rw [map_div, ideleToRayClass_principal, div_one]

/-- The divisor class of a boundary-congruent idele. -/
def boundaryCongruenceDivisorClass (m : Modulus k K) :
    boundaryCongruenceIdeles m →* Multiplicative m.ClassGroup :=
  (QuotientAddGroup.mk' (m.principal.addSubgroupOf m.divAway)).toMultiplicative.comp
    (boundaryCongruenceDivisor m)

omit [HasPrincipalDivisors k K] [Finite k] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
theorem boundaryCongruenceDivisorClass_surjective (m : Modulus k K) :
    Function.Surjective (boundaryCongruenceDivisorClass m) := by
  intro a
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective
    (m.principal.addSubgroupOf m.divAway) a.toAdd
  obtain ⟨x, hx⟩ := boundaryCongruenceDivisor_surjective m (Multiplicative.ofAdd d)
  exact ⟨x, congrArg
    (QuotientAddGroup.mk' (m.principal.addSubgroupOf m.divAway)).toMultiplicative hx⟩

omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
theorem boundaryCongruence_ker_eq (m : Modulus k K) :
    ((ideleToRayClass m).comp (boundaryCongruenceIdeles m).subtype).ker =
      (boundaryCongruenceDivisorClass m).ker := by
  ext a
  change ideleToRayClass m a.val = 1 ↔
    (QuotientAddGroup.mk (boundaryCongruenceDivisor m a).toAdd : m.ClassGroup) = 0
  exact (boundaryCongruence_rayClass_eq_one_iff m a).trans
    (QuotientAddGroup.eq_zero_iff (N := m.principal.addSubgroupOf m.divAway)
      (boundaryCongruenceDivisor m a).toAdd).symm

/-- The idele ray class group is the divisor class group with the same
modulus, including its integer-degree direction. -/
def divisorRayClassEquiv (m : Modulus k K) :
    RayClassGroup m ≃* Multiplicative m.ClassGroup :=
  (QuotientGroup.quotientKerEquivOfSurjective _
    (boundaryCongruence_rayClass_surjective m)).symm.trans
      (QuotientGroup.liftEquiv _ (boundaryCongruenceDivisorClass_surjective m)
        (boundaryCongruence_ker_eq m))

/-- The comparison evaluates a boundary-congruent idele by its original divisor. -/
theorem divisorRayClassEquiv_boundary (m : Modulus k K) (a : boundaryCongruenceIdeles m) :
    divisorRayClassEquiv m (ideleToRayClass m a.val) =
      Multiplicative.ofAdd (QuotientAddGroup.mk (boundaryCongruenceDivisor m a).toAdd) := by
  let g := (ideleToRayClass m).comp (boundaryCongruenceIdeles m).subtype
  let e := QuotientGroup.quotientKerEquivOfSurjective g (boundaryCongruence_rayClass_surjective m)
  have h : e (QuotientGroup.mk a) = ideleToRayClass m a.val := rfl
  rw [← h]
  change QuotientGroup.liftEquiv _ (boundaryCongruenceDivisorClass_surjective m)
    (boundaryCongruence_ker_eq m) (e.symm (e (QuotientGroup.mk a))) = _
  rw [e.symm_apply_apply, QuotientGroup.liftEquiv_mk]
  rfl

/-- The degree in the two presentations uses the same residue degrees. -/
theorem divisorRayClassEquiv_degree (m : Modulus k K) (r : RayClassGroup m) :
    m.classDegree (divisorRayClassEquiv m r).toAdd = (degree m r).toAdd := by
  obtain ⟨a, rfl⟩ := boundaryCongruence_rayClass_surjective m r
  change m.classDegree (divisorRayClassEquiv m (ideleToRayClass m a.val)).toAdd =
    (degree m (ideleToRayClass m a.val)).toAdd
  rw [divisorRayClassEquiv_boundary, toAdd_ofAdd, Modulus.classDegree_mk]
  rfl


/-- The ray class comparison restricted to the kernels of the degree maps. -/
def divisorRayClassToDegreeKernel (m : Modulus k K) :
    (degree m).ker →* Multiplicative m.classDegree.ker where
  toFun a := Multiplicative.ofAdd ⟨(divisorRayClassEquiv m a.val).toAdd, by
    change m.classDegree (divisorRayClassEquiv m a.val).toAdd = 0
    rw [divisorRayClassEquiv_degree]
    exact congrArg Multiplicative.toAdd a.property⟩
  map_one' := by
    apply Multiplicative.ext
    apply Subtype.ext
    change (divisorRayClassEquiv m 1).toAdd = 0
    rw [map_one]
    rfl
  map_mul' a b := by
    apply Multiplicative.ext
    apply Subtype.ext
    change (divisorRayClassEquiv m (a.val * b.val)).toAdd =
      (divisorRayClassEquiv m a.val).toAdd + (divisorRayClassEquiv m b.val).toAdd
    exact congrArg Multiplicative.toAdd (map_mul (divisorRayClassEquiv m) a.val b.val)

/-- The comparison with modulus divisors identifies the two degree-zero groups. -/
def divisorRayClassDegreeZeroEquiv (m : Modulus k K) :
    (degree m).ker ≃* Multiplicative m.ClassGroupZero := by
  let e := divisorRayClassEquiv m
  refine (MulEquiv.ofBijective (divisorRayClassToDegreeKernel m) ⟨?_, ?_⟩).trans
    m.degreeKernelEquiv.symm.toMultiplicative
  · intro a b h
    apply Subtype.ext
    apply e.injective
    apply Multiplicative.ext
    exact congrArg (fun x : Multiplicative m.classDegree.ker => x.toAdd.val) h
  · intro z
    let a := e.symm (Multiplicative.ofAdd z.toAdd.val)
    have ha : a ∈ (degree m).ker := by
      change degree m a = 1
      apply Multiplicative.ext
      rw [← divisorRayClassEquiv_degree m a]
      change m.classDegree ((e (e.symm _)).toAdd) = 0
      rw [e.apply_symm_apply]
      exact z.toAdd.property
    refine ⟨⟨a, ha⟩, ?_⟩
    apply Multiplicative.ext
    apply Subtype.ext
    change (e a).toAdd = z.toAdd.val
    rw [e.apply_symm_apply]
    rfl

/-- Forgetting the degree-zero constraint recovers the full comparison. -/
theorem divisorRayClassDegreeZeroEquiv_include (m : Modulus k K) (a : (degree m).ker) :
    m.includeZero (divisorRayClassDegreeZeroEquiv m a).toAdd =
      (divisorRayClassEquiv m a.val).toAdd := by
  change (m.degreeKernelEquiv
    (m.degreeKernelEquiv.symm (divisorRayClassToDegreeKernel m a).toAdd)).val = _
  rw [AddEquiv.apply_symm_apply]
  rfl

end FunctionField.RayClass
