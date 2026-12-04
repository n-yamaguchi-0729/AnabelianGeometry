/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Basic
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.PrincipalRayKernel
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayProduct
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayReciprocity
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayPrincipalUnitValues
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Divisor
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.AbsoluteFiniteQuotients
public import Nyll.AlgebraicCurves.Places.ValuationRings.SemilocalUnits
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Semilocal units in the original restricted Artin kernel

Inside the existing restricted ray product, require the boundary coordinates
to belong to the existing ordinary-unit subgroups. The preimage of this subgroup
under the original principal map is exactly the original semilocal-unit group.
Restricting the proved absolute reciprocity kernel therefore gives an actual
equivalence from semilocal units to the restricted Artin kernel.

The nonzero-modulus condition is needed only for injectivity. The existing
principal-kernel theorem proves it without a rational boundary point or an exact
constant-field assumption. Boundary splitting and preservation of arithmetic
decomposition groups are not inputs. At interior places the same local symbols
are the integer powers of the original arithmetic Frobenius; at the boundary
the same family retains the actual ordinary-unit coordinates.
-/

@[expose] public section

open AlgebraicCurve LocalClassFieldTheory
open scoped BigOperators

namespace FunctionField.RayClass

section RestrictedSubgroup

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The subgroup of the original ray product having order zero at the
original boundary, expressed through its existing local unit subgroups. -/
def semilocalRaySubgroup (m : Modulus k K) : Subgroup (RayRestrictedProduct m) where
  carrier := {a | ∀ v ∈ m.support, a v ∈ localRayFactorUnits m v}
  one_mem' := fun v _ => (localRayFactorUnits m v).one_mem
  mul_mem' := fun ha hb v hv => (localRayFactorUnits m v).mul_mem (ha v hv) (hb v hv)
  inv_mem' := fun ha v hv => (localRayFactorUnits m v).inv_mem (ha v hv)

/-- Membership is exactly the vanishing of the normalized boundary orders. -/
theorem mem_semilocalRaySubgroup_iff_order (m : Modulus k K) (a : RayRestrictedProduct m) :
    a ∈ semilocalRaySubgroup m ↔
      ∀ v ∈ m.support, (localRayFactorOrder m v (a v)).toAdd = 0 := by
  constructor
  · intro ha v hv
    exact congrArg Multiplicative.toAdd
      ((localRayFactorOrder_eq_one_iff m v (a v)).mpr (ha v hv))
  · intro ha v hv
    apply (localRayFactorOrder_eq_one_iff m v (a v)).mp
    exact Multiplicative.ext (ha v hv)

/-- A one-place family belongs to the semilocal product precisely when its
boundary coordinate, if present, is an ordinary local unit. -/
theorem localRayToRestrictedProduct_mem_semilocalRaySubgroup
    (m : Modulus k K) (v : Place k K) (x : RayLocalFactor m v) :
    localRayToRestrictedProduct m v x ∈ semilocalRaySubgroup m ↔
      v ∈ m.support → x ∈ localRayFactorUnits m v := by
  constructor
  · intro hx hv
    have h := hx v hv
    rw [localRayToRestrictedProduct_same] at h
    exact h
  · intro hx w hw
    by_cases h : w = v
    · subst w
      rw [localRayToRestrictedProduct_same]
      exact hx hw
    · rw [localRayToRestrictedProduct_of_ne m v w x h]
      exact (localRayFactorUnits m w).one_mem

variable [HasPrincipalDivisors k K]

/-- The actual diagonal coordinate has the original normalized order. -/
theorem localRayFactorOrder_principalToRayRestrictedProduct
    (m : Modulus k K) (x : Kˣ) (v : Place k K) :
    (localRayFactorOrder m v (principalToRayRestrictedProduct m x v)).toAdd =
      v.ord (x : K) := by
  change (IdeleGroup.localOrder v
    (Units.map (algebraMap K v.adicCompletion) x)).toAdd = v.ord (x : K)
  exact IdeleGroup.localOrder_algebraMap v x

/-- The original diagonal map detects exactly the original semilocal units;
no image equality or reciprocal reconstruction is assumed. -/
theorem principalToRayRestrictedProduct_mem_semilocalRaySubgroup_iff
    (m : Modulus k K) (x : Kˣ) :
    principalToRayRestrictedProduct m x ∈ semilocalRaySubgroup m ↔
      x ∈ semilocalUnits (m.support : Set (Place k K)) := by
  rw [mem_semilocalRaySubgroup_iff_order]
  constructor
  · intro hx v hv
    exact (localRayFactorOrder_principalToRayRestrictedProduct m x v).symm.trans (hx v hv)
  · intro hx v hv
    exact (localRayFactorOrder_principalToRayRestrictedProduct m x v).trans (hx v hv)

/-- The original principal map restricted to the actual semilocal units. -/
noncomputable def principalToSemilocalRay (m : Modulus k K) :
    semilocalUnits (m.support : Set (Place k K)) →* semilocalRaySubgroup m :=
  ((principalToRayRestrictedProduct m).comp
    (semilocalUnits (m.support : Set (Place k K))).subtype).codRestrict
      (semilocalRaySubgroup m)
      (fun u => (principalToRayRestrictedProduct_mem_semilocalRaySubgroup_iff m u.val).mpr
        u.property)

/-- Restriction retains the same original principal family. -/
theorem principalToSemilocalRay_coe (m : Modulus k K)
    (u : semilocalUnits (m.support : Set (Place k K))) :
    (principalToSemilocalRay m u : RayRestrictedProduct m) =
      principalToRayRestrictedProduct m u.val := rfl

end RestrictedSubgroup

section ActualReciprocity

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [HasPrincipalDivisors k K]

/-- Actual absolute reciprocity restricted to the boundary-unit subgroup. -/
noncomputable def semilocalRayArtin (m : Modulus k K) :
    semilocalRaySubgroup m →*
      localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m :=
  (restrictedProductAbsoluteArtin m).comp (semilocalRaySubgroup m).subtype

/-- The restricted Artin kernel is exactly the image of the original
semilocal units, including at zero modulus. -/
theorem semilocalRayArtin_ker (m : Modulus k K) :
    (semilocalRayArtin m).ker = (principalToSemilocalRay m).range := by
  apply Subgroup.ext
  intro a
  constructor
  · intro ha
    have hker : (a : RayRestrictedProduct m) ∈ (restrictedProductAbsoluteArtin m).ker := ha
    rw [restrictedProductAbsoluteArtin_ker] at hker
    obtain ⟨x, hx⟩ := hker
    have hxunit : x ∈ semilocalUnits (m.support : Set (Place k K)) := by
      apply (principalToRayRestrictedProduct_mem_semilocalRaySubgroup_iff m x).mp
      rw [hx]
      exact a.property
    exact ⟨⟨x, hxunit⟩, Subtype.ext hx⟩
  · rintro ⟨u, rfl⟩
    have hker : principalToRayRestrictedProduct m u.val ∈
        (restrictedProductAbsoluteArtin m).ker := by
      rw [restrictedProductAbsoluteArtin_ker]
      exact ⟨u.val, rfl⟩
    exact hker

/-- A nonempty modulus makes the original semilocal principal map injective.
The original principal-kernel equivalence supplies the injectivity, without
requiring split points or an additional full-constant-field hypothesis. -/
theorem principalToSemilocalRay_injective (m : Modulus k K) (hm : m ≠ 0) :
    Function.Injective (principalToSemilocalRay m) := by
  intro u w huw
  have hvalues : principalToRayRestrictedProduct m u.val =
      principalToRayRestrictedProduct m w.val :=
    congrArg (fun a : semilocalRaySubgroup m => (a : RayRestrictedProduct m)) huw
  apply Subtype.ext
  apply (principalRestrictedArtinKernelEquiv m hm).injective
  apply Subtype.ext
  exact (principalRestrictedArtinKernelEquiv_coe m hm u.val).trans
    (hvalues.trans (principalRestrictedArtinKernelEquiv_coe m hm w.val).symm)

/-- The actual semilocal units are the kernel of the original Artin map on
the boundary-unit subgroup of the original restricted ray product. -/
noncomputable def semilocalPrincipalArtinKernelEquiv (m : Modulus k K) (hm : m ≠ 0) :
    semilocalUnits (m.support : Set (Place k K)) ≃* (semilocalRayArtin m).ker :=
  (MonoidHom.ofInjective (principalToSemilocalRay_injective m hm)).trans
    (MulEquiv.subgroupCongr (semilocalRayArtin_ker m).symm)

/-- The kernel equivalence retains the same original principal family. -/
theorem semilocalPrincipalArtinKernelEquiv_coe (m : Modulus k K) (hm : m ≠ 0)
    (u : semilocalUnits (m.support : Set (Place k K))) :
    (semilocalPrincipalArtinKernelEquiv m hm u).val.val =
      principalToRayRestrictedProduct m u.val := rfl

/-- Each recovered kernel coordinate is the literal completion image. -/
theorem semilocalPrincipalArtinKernelEquiv_apply (m : Modulus k K) (hm : m ≠ 0)
    (u : semilocalUnits (m.support : Set (Place k K))) (v : Place k K) :
    (semilocalPrincipalArtinKernelEquiv m hm u).val.val v =
      QuotientGroup.mk' (localHigherUnitGroup v (m v))
        (Units.map (algebraMap K v.adicCompletion) u.val) := rfl

/-- Inverting the actual kernel equivalence recovers its same principal family. -/
theorem semilocalPrincipalArtinKernelEquiv_symm_coe (m : Modulus k K) (hm : m ≠ 0)
    (a : (semilocalRayArtin m).ker) :
    principalToRayRestrictedProduct m
        ((semilocalPrincipalArtinKernelEquiv m hm).symm a).val = a.val.val := by
  have h := congrArg (fun b : (semilocalRayArtin m).ker => b.val.val)
    ((semilocalPrincipalArtinKernelEquiv m hm).apply_symm_apply a)
  exact (semilocalPrincipalArtinKernelEquiv_coe m hm
    ((semilocalPrincipalArtinKernelEquiv m hm).symm a)).symm.trans h

/-- Every coordinate order is the original function valuation, also away
from the boundary. -/
theorem semilocalPrincipalArtinKernelEquiv_order (m : Modulus k K) (hm : m ≠ 0)
    (u : semilocalUnits (m.support : Set (Place k K))) (v : Place k K) :
    (localRayFactorOrder m v ((semilocalPrincipalArtinKernelEquiv m hm u).val.val v)).toAdd =
      v.ord (u.val : K) := by
  rw [semilocalPrincipalArtinKernelEquiv_coe]
  exact localRayFactorOrder_principalToRayRestrictedProduct m u.val v

/-- At each reduced boundary component, triviality of the same coordinate
is exactly the original residue-value-one condition. -/
theorem semilocalPrincipalArtinKernelEquiv_boundary_hasValue
    (m : Modulus k K) (hm : m ≠ 0)
    (u : semilocalUnits (m.support : Set (Place k K)))
    (v : Place k K) (hv : m v = 1) :
    (semilocalPrincipalArtinKernelEquiv m hm u).val.val v = 1 ↔
      v.HasValue (u.val : K) 1 := by
  rw [semilocalPrincipalArtinKernelEquiv_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, hv]
  exact completion_mem_localHigherUnitGroup_one_iff_hasValue v u.val

/-- Actual reciprocity of a semilocal family is a finite product of the
original interior Frobenius powers and the original boundary local symbols.
The boundary coordinates already lie in localRayFactorUnits by membership
in semilocalRaySubgroup; no arithmetic decomposition comparison is used. -/
theorem semilocalRayArtin_eq_prod_frobenius_boundary
    (m : Modulus k K) (a : semilocalRaySubgroup m) :
    let : CommGroup (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) :=
      @QuotientGroup.Quotient.commGroup (localAbsoluteAbelianProfinite K)
        (localAbsoluteAbelianProfiniteCommGroup K) (artinRaySubgroup m)
    let s := (restrictedRay_finite_support m a.val).toFinset
    semilocalRayArtin m a = ∏ v ∈ s,
      if hv : m v = 0 then
        arithmeticRayFrobenius m v hv ^ (localRayFactorOrder m v (a.val v)).toAdd
      else localRayAbsoluteArtin m v (a.val v) := by
  classical
  intro quotientCommGroup s
  have hs (v : Place k K) (hv : v ∉ s) : a.val v = 1 := by
    by_contra hne
    exact hv ((restrictedRay_finite_support m a.val).mem_toFinset.mpr hne)
  have hprod := restrictedRay_eq_prod_local m a.val s hs
  calc
    semilocalRayArtin m a = restrictedProductAbsoluteArtin m
        (∏ v ∈ s, localRayToRestrictedProduct m v (a.val v)) :=
      congrArg (restrictedProductAbsoluteArtin m) hprod.symm
    _ = ∏ v ∈ s, localRayAbsoluteArtin m v (a.val v) :=
      map_prod (restrictedProductAbsoluteArtin m)
        (fun v => localRayToRestrictedProduct m v (a.val v)) s
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : m v = 0
      · rw [dite_eq_left hv]
        exact localRayAbsoluteArtin_eq_arithmeticFrobenius_zpow m v hv (a.val v)
      · rw [dite_eq_right hv]

end ActualReciprocity

end FunctionField.RayClass
