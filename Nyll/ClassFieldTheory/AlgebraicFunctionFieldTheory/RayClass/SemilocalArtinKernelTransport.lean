/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map
public import Nyll.AlgebraicCurves.Places.ValuationRings.SemilocalUnits
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.InteriorFrobeniusDetection
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayProduct
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayArtinTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayFactorTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayReciprocity
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayTransport
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.AbsoluteFiniteQuotients

/-! # Semilocal units and the transported Artin kernel -/

@[expose] public section

open AlgebraicCurve LocalClassFieldTheory

namespace FunctionField.RayClass

variable {k K k' K' : Type*}
  [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
  [FunctionField k K] [HasPrincipalDivisors k K]
  [Field k'] [Finite k'] [Field K'] [Algebra k' K']
  [Algebra (RatFunc k') K'] [IsScalarTower k' (RatFunc k') K']
  [FunctionField k' K'] [HasPrincipalDivisors k' K']

variable (m : Modulus k K) (n : Modulus k' K') (e : Place k K ≃ Place k' K')
  (hzero : ∀ v, m v = 0 ↔ n (e v) = 0)
  (φ : ∀ v, m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n (e v))
  (ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃*
    (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n))
  (hfrob : ∀ (v : Place k K) (hv : m v = 0),
    ρ (arithmeticRayFrobenius m v hv) = arithmeticRayFrobenius n (e v) ((hzero v).mp hv))
  (hunit : ∀ (v : Place k K) (hv : m v ≠ 0) (a : localRayFactorUnits m v),
    localRayAbsoluteArtin n (e v) (φ v hv a).val =
      ρ (localRayAbsoluteArtin m v a.val))

local notation "E" => semilocalRayEquiv m n e hzero φ

include ρ hfrob hunit in
/-- The proved Artin square transports the original kernel onto the original kernel. -/
theorem semilocalRayEquiv_map_ker :
    (semilocalRayArtin m).ker.map (E).toMonoidHom = (semilocalRayArtin n).ker := by
  have hcomp := semilocalRayArtin_comp_equiv m n e hzero φ ρ hfrob hunit
  have hpre : (semilocalRayArtin n).ker.comap (E).toMonoidHom =
      (semilocalRayArtin m).ker :=
    (MonoidHom.comap_ker (semilocalRayArtin n) (E).toMonoidHom).trans
      ((congrArg MonoidHom.ker hcomp).trans
        (MonoidHom.ker_mulEquiv_comp (semilocalRayArtin m) ρ))
  exact (congrArg (Subgroup.map (E).toMonoidHom) hpre.symm).trans
    (Subgroup.map_comap_eq_self_of_surjective (E).surjective (semilocalRayArtin n).ker)

/-- Restrict the same transport to the existing Artin kernels. -/
noncomputable def semilocalRayKernelEquiv :
    (semilocalRayArtin m).ker ≃* (semilocalRayArtin n).ker :=
  ((E).subgroupMap (semilocalRayArtin m).ker).trans
    (MulEquiv.subgroupCongr (semilocalRayEquiv_map_ker m n e hzero φ ρ hfrob hunit))

/-- The kernel equivalence retains the same original semilocal family. -/
theorem semilocalRayKernelEquiv_coe (a : (semilocalRayArtin m).ker) :
    (semilocalRayKernelEquiv m n e hzero φ ρ hfrob hunit a).val = E a.val :=
  (MulEquiv.subgroupCongr_apply
    (semilocalRayEquiv_map_ker m n e hzero φ ρ hfrob hunit)
    ((E).subgroupMap (semilocalRayArtin m).ker a)).trans
      (MulEquiv.coe_subgroupMap_apply E (semilocalRayArtin m).ker a)

variable (hm : m ≠ 0) (hn : n ≠ 0)

/-- Recover the actual semilocal units from the original transported Artin kernel. -/
noncomputable def semilocalUnitsEquivOfRay :
    semilocalUnits (m.support : Set (Place k K)) ≃*
      semilocalUnits (n.support : Set (Place k' K')) :=
  (semilocalPrincipalArtinKernelEquiv m hm).trans
    ((semilocalRayKernelEquiv m n e hzero φ ρ hfrob hunit).trans
      (semilocalPrincipalArtinKernelEquiv n hn).symm)

/-- The recovered units have exactly the original transported principal family. -/
theorem semilocalUnitsEquivOfRay_principal
    (u : semilocalUnits (m.support : Set (Place k K))) :
    principalToRayRestrictedProduct n
        (semilocalUnitsEquivOfRay m n e hzero φ ρ hfrob hunit hm hn u).val =
      (E (principalToSemilocalRay m u)).val :=
  (semilocalPrincipalArtinKernelEquiv_symm_coe n hn
    (semilocalRayKernelEquiv m n e hzero φ ρ hfrob hunit
      (semilocalPrincipalArtinKernelEquiv m hm u))).trans
        (congrArg (fun a : semilocalRaySubgroup n => a.val)
          (semilocalRayKernelEquiv_coe m n e hzero φ ρ hfrob hunit
            (semilocalPrincipalArtinKernelEquiv m hm u)))

/-- Every original place order is preserved by the recovered unit equivalence. -/
theorem semilocalUnitsEquivOfRay_order
    (u : semilocalUnits (m.support : Set (Place k K))) (v : Place k K) :
    (e v).ord
        ((semilocalUnitsEquivOfRay m n e hzero φ ρ hfrob hunit hm hn u).val : K') =
      v.ord (u.val : K) := by
  let u' := semilocalUnitsEquivOfRay m n e hzero φ ρ hfrob hunit hm hn u
  calc
    (e v).ord (u'.val : K') =
        (localRayFactorOrder n (e v)
          (principalToRayRestrictedProduct n u'.val (e v))).toAdd :=
      (localRayFactorOrder_principalToRayRestrictedProduct n u'.val (e v)).symm
    _ = (localRayFactorOrder n (e v)
        ((E (principalToSemilocalRay m u)).val (e v))).toAdd :=
      congrArg (fun a : RayRestrictedProduct n =>
        (localRayFactorOrder n (e v) (a (e v))).toAdd)
        (semilocalUnitsEquivOfRay_principal m n e hzero φ ρ hfrob hunit hm hn u)
    _ = (localRayFactorOrder m v ((principalToSemilocalRay m u).val v)).toAdd :=
      congrArg Multiplicative.toAdd
        (semilocalRayEquiv_order m n e hzero φ (principalToSemilocalRay m u) v)
    _ = v.ord (u.val : K) := localRayFactorOrder_principalToRayRestrictedProduct m u.val v

/-- At matched reduced boundary components, the recovered actual units have
residue value one at precisely the same places. -/
theorem semilocalUnitsEquivOfRay_boundary_hasValue
    (u : semilocalUnits (m.support : Set (Place k K))) (v : Place k K)
    (hv : m v = 1) (hw : n (e v) = 1) :
    v.HasValue (u.val : K) 1 ↔
      (e v).HasValue
        ((semilocalUnitsEquivOfRay m n e hzero φ ρ hfrob hunit hm hn u).val : K') 1 := by
  let u' := semilocalUnitsEquivOfRay m n e hzero φ ρ hfrob hunit hm hn u
  let a := principalToSemilocalRay m u
  let T := semilocalRayFactorEquiv m n v (e v) (hzero v) (φ v)
  let x : semilocalRayFactor m v := ⟨a.val v, a.property v⟩
  have hfamily := semilocalUnitsEquivOfRay_principal m n e hzero φ ρ hfrob hunit hm hn u
  have hcoordinate : (semilocalPrincipalArtinKernelEquiv n hn u').val.val (e v) =
      (T x).val :=
    (congrArg (fun b : RayRestrictedProduct n => b (e v)) hfamily).trans
      (semilocalRayEquiv_apply m n e hzero φ a v)
  have hsource := semilocalPrincipalArtinKernelEquiv_boundary_hasValue m hm u v hv
  have htarget := semilocalPrincipalArtinKernelEquiv_boundary_hasValue n hn u' (e v) hw
  refine hsource.symm.trans (Iff.trans ?_ htarget)
  change x.val = 1 ↔ (semilocalPrincipalArtinKernelEquiv n hn u').val.val (e v) = 1
  rw [hcoordinate]
  constructor
  · intro hx
    have hx' : x = 1 := Subtype.ext hx
    exact (congrArg (fun b : semilocalRayFactor m v => (T b).val) hx').trans
      (congrArg Subtype.val (map_one T))
  · intro hx
    have hx' : T x = 1 := Subtype.ext hx
    exact congrArg Subtype.val (T.injective (hx'.trans (map_one T).symm))

end FunctionField.RayClass

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [HasPrincipalDivisors k K]

/-- Original orders and original boundary principal symbols distinguish
semilocal functions. This is the uniqueness used when comparing native
constant-stage maps on overlaps. -/
theorem semilocalUnit_eq_of_orders_of_boundaryArtin
    (m : Modulus k K) (hcard : 1 < m.support.card)
    (u v : semilocalUnits (m.support : Set (Place k K)))
    (horder : ∀ w : Place k K, w.ord (u.val : K) = w.ord (v.val : K))
    (hboundary : ∀ w : m.support,
      localRayAbsoluteArtin m w.val (principalToRayRestrictedProduct m u.val w.val) =
        localRayAbsoluteArtin m w.val (principalToRayRestrictedProduct m v.val w.val)) :
    u = v := by
  have hm : m ≠ 0 := by
    intro h
    have hc : 1 < 0 := by simpa only [h, Finsupp.support_zero, Finset.card_empty] using hcard
    omega
  apply principalToSemilocalRay_injective m hm
  apply Subtype.ext
  apply RestrictedProduct.ext
  intro w
  by_cases hw : m w = 0
  · apply (unramifiedLocalRayFactorEquiv m w hw).injective
    apply Multiplicative.ext
    exact (localRayFactorOrder_principalToRayRestrictedProduct m u.val w).trans
      ((horder w).trans (localRayFactorOrder_principalToRayRestrictedProduct m v.val w).symm)
  · have hother : ∃ z : Place k K, z ≠ w ∧ m z ≠ 0 := by
      obtain ⟨z, hz, hne⟩ := Finset.exists_mem_ne hcard w
      exact ⟨z, hne, Finsupp.mem_support_iff.mp hz⟩
    exact localRayAbsoluteArtin_injective m w hother
      (hboundary ⟨w, Finsupp.mem_support_iff.mpr hw⟩)

end FunctionField.RayClass
