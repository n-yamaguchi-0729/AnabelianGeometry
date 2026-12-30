/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Logic.Equiv.Basic
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalArtinKernelTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayArtinTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayGenerators

/-! # Finite support and the semilocal Artin kernel -/

@[expose] public section

open AlgebraicCurve LocalClassFieldTheory

namespace FunctionField.RayClass

open scoped BigOperators

section FiniteSupport

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Original boundary units whose principal divisors are supported on a
specified finite set. The set may be just the rational places. -/
def semilocalUnitsWithDivisorSupport (m : Modulus k K) (S : Finset (Place k K)) :
    Subgroup Kˣ :=
  semilocalUnits (m.support : Set (Place k K)) ⊓
    semilocalUnits ((S : Set (Place k K))ᶜ)

/-- Extend finitely many allowed coordinates by the identity, inside the
original semilocal ray group. -/
noncomputable def semilocalRayFiniteEmbedding
    (m : Modulus k K) (S : Finset (Place k K)) :
    (∀ v : S, semilocalRayFactor m v.val) →* semilocalRaySubgroup m := by
  classical
  exact
    { toFun := fun a => ∏ v : S, localRayToSemilocal m v.val (a v)
      map_one' := by simp only [Pi.one_apply, map_one, Finset.prod_const_one]
      map_mul' := fun a b => by
        simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib] }

/-- Each retained coordinate is literally the original coordinate. -/
theorem semilocalRayFiniteEmbedding_apply
    (m : Modulus k K) (S : Finset (Place k K))
    (a : ∀ v : S, semilocalRayFactor m v.val) (v : S) :
    (semilocalRayFiniteEmbedding m S a).val v.val = (a v).val := by
  classical
  let ev : semilocalRaySubgroup m →* RayLocalFactor m v.val :=
    { toFun := fun b => b.val v.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  change ev (∏ w : S, localRayToSemilocal m w.val (a w)) = (a v).val
  refine (map_prod (M := semilocalRaySubgroup m) (N := RayLocalFactor m v.val)
    ev (fun w : S => localRayToSemilocal m w.val (a w))
    Finset.univ).trans ?_
  refine (Finset.prod_eq_single v ?_ ?_).trans
    (localRayToRestrictedProduct_same m v.val (a v).val)
  · intro w _ hw
    exact localRayToRestrictedProduct_of_ne m w.val v.val (a w).val
      (fun h => hw (Subtype.ext h.symm))
  · intro hv
    exact False.elim (hv (Finset.mem_univ v))

/-- Every omitted coordinate is the identity. -/
theorem semilocalRayFiniteEmbedding_of_not_mem
    (m : Modulus k K) (S : Finset (Place k K))
    (a : ∀ v : S, semilocalRayFactor m v.val)
    (v : Place k K) (hv : v ∉ S) :
    (semilocalRayFiniteEmbedding m S a).val v = 1 := by
  classical
  let ev : semilocalRaySubgroup m →* RayLocalFactor m v :=
    { toFun := fun b => b.val v
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  change ev (∏ w : S, localRayToSemilocal m w.val (a w)) = 1
  refine (map_prod (M := semilocalRaySubgroup m) (N := RayLocalFactor m v)
    ev (fun w : S => localRayToSemilocal m w.val (a w))
    Finset.univ).trans (Finset.prod_eq_one (fun w _ => ?_))
  exact localRayToRestrictedProduct_of_ne m w.val v (a w).val
    (fun h => hv (h.symm ▸ w.property))

/-- The finite extension map does not identify distinct original coordinates. -/
theorem semilocalRayFiniteEmbedding_injective
    (m : Modulus k K) (S : Finset (Place k K)) :
    Function.Injective (semilocalRayFiniteEmbedding m S) := by
  intro a b hab
  funext v
  apply Subtype.ext
  exact (semilocalRayFiniteEmbedding_apply m S a v).symm.trans
    ((congrArg (fun c : semilocalRaySubgroup m => c.val v.val) hab).trans
      (semilocalRayFiniteEmbedding_apply m S b v))

variable [HasPrincipalDivisors k K]

/-- The literal principal coordinates of an original supported semilocal unit. -/
noncomputable def principalToSemilocalRayFinite
    (m : Modulus k K) (S : Finset (Place k K)) :
    semilocalUnitsWithDivisorSupport m S →*
      (∀ v : S, semilocalRayFactor m v.val) where
  toFun u v := ⟨principalToRayRestrictedProduct m u.val v.val,
    (principalToSemilocalRay m ⟨u.val, u.property.1⟩).property v.val⟩
  map_one' := by
    funext v
    apply Subtype.ext
    exact congrArg (fun a : RayRestrictedProduct m => a v.val)
      (map_one (principalToRayRestrictedProduct m))
  map_mul' u w := by
    funext v
    apply Subtype.ext
    exact congrArg (fun a : RayRestrictedProduct m => a v.val)
      (map_mul (principalToRayRestrictedProduct m) u.val w.val)

/-- If all boundary places are retained, the finite family reconstructs the
same original principal family, without assuming an equality of kernels. -/
theorem semilocalRayFiniteEmbedding_principal
    (m : Modulus k K) (S : Finset (Place k K)) (hS : m.support ⊆ S)
    (u : semilocalUnitsWithDivisorSupport m S) :
    semilocalRayFiniteEmbedding m S (principalToSemilocalRayFinite m S u) =
      principalToSemilocalRay m ⟨u.val, u.property.1⟩ := by
  classical
  apply Subtype.ext
  apply RestrictedProduct.ext
  intro v
  by_cases hv : v ∈ S
  · exact semilocalRayFiniteEmbedding_apply m S
      (principalToSemilocalRayFinite m S u) ⟨v, hv⟩
  · have hm : m v = 0 := by
      by_contra h
      exact hv (hS (Finsupp.mem_support_iff.mpr h))
    have hx : principalToRayRestrictedProduct m u.val v = 1 := by
      apply (unramifiedLocalRayFactorEquiv m v hm).injective
      change localRayFactorOrder m v
          (principalToRayRestrictedProduct m u.val v) = localRayFactorOrder m v 1
      exact (Multiplicative.ext
        ((localRayFactorOrder_principalToRayRestrictedProduct m u.val v).trans
          (u.property.2 v hv))).trans (map_one (localRayFactorOrder m v)).symm
    exact (semilocalRayFiniteEmbedding_of_not_mem m S
      (principalToSemilocalRayFinite m S u) v hv).trans hx.symm

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
  [FunctionField k K]

/-- Actual reciprocity on the specified original finite set of coordinates. -/
noncomputable def semilocalRayFiniteArtin
    (m : Modulus k K) (S : Finset (Place k K)) :
    (∀ v : S, semilocalRayFactor m v.val) →*
      localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m :=
  (semilocalRayArtin m).comp (semilocalRayFiniteEmbedding m S)

/-- The finite Artin kernel consists exactly of the original functions
having zero orders outside the selected places and at the boundary. -/
theorem semilocalRayFiniteArtin_ker
    (m : Modulus k K) (S : Finset (Place k K)) (hS : m.support ⊆ S) :
    (semilocalRayFiniteArtin m S).ker = (principalToSemilocalRayFinite m S).range := by
  apply Subgroup.ext
  intro a
  constructor
  · intro ha
    have hker : semilocalRayFiniteEmbedding m S a ∈ (semilocalRayArtin m).ker := ha
    rw [semilocalRayArtin_ker] at hker
    obtain ⟨u, hu⟩ := hker
    have hout : u.val ∈ semilocalUnits ((S : Set (Place k K))ᶜ) := by
      intro v hv
      have hc : principalToRayRestrictedProduct m u.val v = 1 :=
        (congrArg (fun b : semilocalRaySubgroup m => b.val v) hu).trans
          (semilocalRayFiniteEmbedding_of_not_mem m S a v hv)
      simpa only [hc, map_one, toAdd_one] using
        (localRayFactorOrder_principalToRayRestrictedProduct m u.val v).symm
    refine ⟨⟨u.val, u.property, hout⟩, ?_⟩
    apply semilocalRayFiniteEmbedding_injective m S
    exact (semilocalRayFiniteEmbedding_principal m S hS ⟨u.val, u.property, hout⟩).trans hu
  · rintro ⟨u, rfl⟩
    change semilocalRayArtin m
      (semilocalRayFiniteEmbedding m S (principalToSemilocalRayFinite m S u)) = 1
    rw [semilocalRayFiniteEmbedding_principal m S hS]
    have hker : principalToSemilocalRay m ⟨u.val, u.property.1⟩ ∈
        (semilocalRayArtin m).ker := by
      rw [semilocalRayArtin_ker]
      exact ⟨⟨u.val, u.property.1⟩, rfl⟩
    exact hker

/-- The actual finite principal coordinates distinguish the original
functions once the modulus is nonempty. -/
theorem principalToSemilocalRayFinite_injective
    (m : Modulus k K) (S : Finset (Place k K)) (hS : m.support ⊆ S) (hm : m ≠ 0) :
    Function.Injective (principalToSemilocalRayFinite m S) := by
  intro u w huw
  have hfull : principalToSemilocalRay m ⟨u.val, u.property.1⟩ =
      principalToSemilocalRay m ⟨w.val, w.property.1⟩ :=
    (semilocalRayFiniteEmbedding_principal m S hS u).symm.trans
      ((congrArg (semilocalRayFiniteEmbedding m S) huw).trans
        (semilocalRayFiniteEmbedding_principal m S hS w))
  exact Subtype.ext (congrArg
    (fun x : semilocalUnits (m.support : Set (Place k K)) => x.val)
    (principalToSemilocalRay_injective m hm hfull))

/-- Actual supported functions are the actual finite Artin kernel. -/
noncomputable def semilocalPrincipalFiniteArtinKernelEquiv
    (m : Modulus k K) (S : Finset (Place k K)) (hS : m.support ⊆ S) (hm : m ≠ 0) :
    semilocalUnitsWithDivisorSupport m S ≃* (semilocalRayFiniteArtin m S).ker :=
  (MonoidHom.ofInjective (principalToSemilocalRayFinite_injective m S hS hm)).trans
    (MulEquiv.subgroupCongr (semilocalRayFiniteArtin_ker m S hS).symm)

/-- Recovering a function from the finite kernel retains all selected
principal coordinates. -/
theorem semilocalPrincipalFiniteArtinKernelEquiv_symm_coe
    (m : Modulus k K) (S : Finset (Place k K)) (hS : m.support ⊆ S) (hm : m ≠ 0)
    (a : (semilocalRayFiniteArtin m S).ker) :
    principalToSemilocalRayFinite m S
        ((semilocalPrincipalFiniteArtinKernelEquiv m S hS hm).symm a) = a.val :=
  congrArg Subtype.val
    ((semilocalPrincipalFiniteArtinKernelEquiv m S hS hm).apply_symm_apply a)

end FiniteSupport

section FiniteTransport

variable {k K k' K' : Type*}
  [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']

variable (m : Modulus k K) (n : Modulus k' K')
  (S : Finset (Place k K)) (T : Finset (Place k' K')) (e : S ≃ T)
  (hzero : ∀ v : S, m v.val = 0 ↔ n (e v).val = 0)
  (φ : ∀ v : S, m v.val ≠ 0 →
    localRayFactorUnits m v.val ≃* localRayFactorUnits n (e v).val)

/-- Transport only the selected places, using boundary unit maps and the
original integer order on the interior. No other place correspondence is used. -/
noncomputable def semilocalRayFiniteEquiv :
    (∀ v : S, semilocalRayFactor m v.val) ≃*
      (∀ w : T, semilocalRayFactor n w.val) := by
  let F v := semilocalRayFactorEquiv m n v.val (e v).val (hzero v) (φ v)
  exact
    { toEquiv := e.piCongr (fun v => (F v).toEquiv)
      map_mul' := fun a b => by
        funext w
        obtain ⟨v, rfl⟩ := e.surjective w
        exact (Equiv.piCongr_apply_apply
          (Z := fun w : T => semilocalRayFactor n w.val)
          e (fun v => (F v).toEquiv) (a * b) v).trans
          ((map_mul (F v) (a v) (b v)).trans
            (congrArg₂ (fun x y : semilocalRayFactor n (e v).val => x * y)
              (Equiv.piCongr_apply_apply
                (Z := fun w : T => semilocalRayFactor n w.val)
                e (fun v => (F v).toEquiv) a v).symm
              (Equiv.piCongr_apply_apply
                (Z := fun w : T => semilocalRayFactor n w.val)
                e (fun v => (F v).toEquiv) b v).symm)) }

/-- The finite transport uses exactly the specified original local map. -/
theorem semilocalRayFiniteEquiv_apply
    (a : ∀ v : S, semilocalRayFactor m v.val) (v : S) :
    semilocalRayFiniteEquiv m n S T e hzero φ a (e v) =
      semilocalRayFactorEquiv m n v.val (e v).val (hzero v) (φ v) (a v) :=
  Equiv.piCongr_apply_apply (Z := fun w : T => semilocalRayFactor n w.val) e
    (fun v => (semilocalRayFactorEquiv m n v.val (e v).val (hzero v) (φ v)).toEquiv) a v

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
  [FunctionField k K] [HasPrincipalDivisors k K]
  [Finite k'] [Algebra (RatFunc k') K'] [IsScalarTower k' (RatFunc k') K']
  [FunctionField k' K'] [HasPrincipalDivisors k' K']
  (ρ : (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) ≃*
    (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n))
  (hfrob : ∀ (v : S) (hv : m v.val = 0),
    ρ (arithmeticRayFrobenius m v.val hv) =
      arithmeticRayFrobenius n (e v).val ((hzero v).mp hv))
  (hunit : ∀ (v : S) (hv : m v.val ≠ 0) (a : localRayFactorUnits m v.val),
    localRayAbsoluteArtin n (e v).val (φ v hv a).val =
      ρ (localRayAbsoluteArtin m v.val a.val))

local notation "E" => semilocalRayFiniteEquiv m n S T e hzero φ

include hfrob hunit in
/-- Only the selected interior Frobenius values and boundary unit symbols
are needed for the original finite Artin square. -/
theorem semilocalRayFiniteArtin_comp_equiv :
    (semilocalRayFiniteArtin n T).comp (E).toMonoidHom =
      ρ.toMonoidHom.comp (semilocalRayFiniteArtin m S) := by
  classical
  let : CommGroup (localAbsoluteAbelianProfinite K ⧸ artinRaySubgroup m) :=
    @QuotientGroup.Quotient.commGroup (localAbsoluteAbelianProfinite K)
      (localAbsoluteAbelianProfiniteCommGroup K) (artinRaySubgroup m)
  let : CommGroup (localAbsoluteAbelianProfinite K' ⧸ artinRaySubgroup n) :=
    @QuotientGroup.Quotient.commGroup (localAbsoluteAbelianProfinite K')
      (localAbsoluteAbelianProfiniteCommGroup K') (artinRaySubgroup n)
  apply MonoidHom.ext
  intro a
  calc
    semilocalRayFiniteArtin n T (E a) =
        ∏ w : T, localRayAbsoluteArtin n w.val (E a w).val :=
      map_prod (semilocalRayArtin n)
        (fun w : T => localRayToSemilocal n w.val (E a w)) Finset.univ
    _ = ∏ v : S, localRayAbsoluteArtin n (e v).val (E a (e v)).val :=
      (e.prod_comp (fun w : T => localRayAbsoluteArtin n w.val (E a w).val)).symm
    _ = ∏ v : S, ρ (localRayAbsoluteArtin m v.val (a v).val) := by
      apply Finset.prod_congr rfl
      intro v _
      rw [semilocalRayFiniteEquiv_apply]
      exact localRayAbsoluteArtin_semilocalRayFactorEquiv m n v.val (e v).val
        (hzero v) (φ v) ρ (hfrob v) (hunit v) (a v)
    _ = ρ (semilocalRayFiniteArtin m S a) :=
      (map_prod ρ (fun v : S => localRayAbsoluteArtin m v.val (a v).val)
        Finset.univ).symm.trans
          (congrArg ρ (map_prod (semilocalRayArtin m)
            (fun v : S => localRayToSemilocal m v.val (a v)) Finset.univ).symm)

include ρ hfrob hunit in
/-- The proved square transports the original finite Artin kernel. -/
theorem semilocalRayFiniteEquiv_map_ker :
    (semilocalRayFiniteArtin m S).ker.map (E).toMonoidHom =
      (semilocalRayFiniteArtin n T).ker := by
  have hcomp := semilocalRayFiniteArtin_comp_equiv m n S T e hzero φ ρ hfrob hunit
  have hpre : (semilocalRayFiniteArtin n T).ker.comap (E).toMonoidHom =
      (semilocalRayFiniteArtin m S).ker :=
    (MonoidHom.comap_ker (semilocalRayFiniteArtin n T) (E).toMonoidHom).trans
      ((congrArg MonoidHom.ker hcomp).trans
        (MonoidHom.ker_mulEquiv_comp (semilocalRayFiniteArtin m S) ρ))
  exact (congrArg (Subgroup.map (E).toMonoidHom) hpre.symm).trans
    (Subgroup.map_comap_eq_self_of_surjective (E).surjective
      (semilocalRayFiniteArtin n T).ker)

/-- Restrict the same coordinate map to the original finite kernels. -/
noncomputable def semilocalRayFiniteKernelEquiv :
    (semilocalRayFiniteArtin m S).ker ≃* (semilocalRayFiniteArtin n T).ker :=
  ((E).subgroupMap (semilocalRayFiniteArtin m S).ker).trans
    (MulEquiv.subgroupCongr
      (semilocalRayFiniteEquiv_map_ker m n S T e hzero φ ρ hfrob hunit))

/-- The kernel map retains the original selected coordinates. -/
theorem semilocalRayFiniteKernelEquiv_coe (a : (semilocalRayFiniteArtin m S).ker) :
    (semilocalRayFiniteKernelEquiv m n S T e hzero φ ρ hfrob hunit a).val = E a.val :=
  (MulEquiv.subgroupCongr_apply
    (semilocalRayFiniteEquiv_map_ker m n S T e hzero φ ρ hfrob hunit)
    ((E).subgroupMap (semilocalRayFiniteArtin m S).ker a)).trans
      (MulEquiv.coe_subgroupMap_apply E (semilocalRayFiniteArtin m S).ker a)

variable (hS : m.support ⊆ S) (hT : n.support ⊆ T) (hm : m ≠ 0) (hn : n ≠ 0)

/-- Recover the actual supported function groups from selected-place
Frobenius and boundary-unit transport. There is no all-place equivalence input. -/
noncomputable def semilocalUnitsWithDivisorSupportEquivOfRay :
    semilocalUnitsWithDivisorSupport m S ≃* semilocalUnitsWithDivisorSupport n T :=
  (semilocalPrincipalFiniteArtinKernelEquiv m S hS hm).trans
    ((semilocalRayFiniteKernelEquiv m n S T e hzero φ ρ hfrob hunit).trans
      (semilocalPrincipalFiniteArtinKernelEquiv n T hT hn).symm)

/-- Every recovered selected principal coordinate is the original transported one. -/
theorem semilocalUnitsWithDivisorSupportEquivOfRay_principal
    (u : semilocalUnitsWithDivisorSupport m S) :
    principalToSemilocalRayFinite n T
        (semilocalUnitsWithDivisorSupportEquivOfRay m n S T e hzero φ ρ hfrob hunit
          hS hT hm hn u) = E (principalToSemilocalRayFinite m S u) :=
  (semilocalPrincipalFiniteArtinKernelEquiv_symm_coe n T hT hn
    (semilocalRayFiniteKernelEquiv m n S T e hzero φ ρ hfrob hunit
      (semilocalPrincipalFiniteArtinKernelEquiv m S hS hm u))).trans
        (semilocalRayFiniteKernelEquiv_coe m n S T e hzero φ ρ hfrob hunit
          (semilocalPrincipalFiniteArtinKernelEquiv m S hS hm u))

/-- The recovered functions preserve the order at every matched selected place. -/
theorem semilocalUnitsWithDivisorSupportEquivOfRay_order
    (u : semilocalUnitsWithDivisorSupport m S) (v : S) :
    (e v).val.ord
        ((semilocalUnitsWithDivisorSupportEquivOfRay m n S T e hzero φ ρ hfrob hunit
          hS hT hm hn u).val : K') = v.val.ord (u.val : K) := by
  let u' := semilocalUnitsWithDivisorSupportEquivOfRay m n S T e hzero φ ρ hfrob hunit
    hS hT hm hn u
  have hc : principalToRayRestrictedProduct n u'.val (e v).val =
      (semilocalRayFactorEquiv m n v.val (e v).val (hzero v) (φ v)
        (principalToSemilocalRayFinite m S u v)).val :=
    (congrArg (fun a : ∀ w : T, semilocalRayFactor n w.val => (a (e v)).val)
      (semilocalUnitsWithDivisorSupportEquivOfRay_principal
        m n S T e hzero φ ρ hfrob hunit hS hT hm hn u)).trans
      (congrArg Subtype.val (semilocalRayFiniteEquiv_apply m n S T e hzero φ
        (principalToSemilocalRayFinite m S u) v))
  calc
    (e v).val.ord (u'.val : K') =
        (localRayFactorOrder n (e v).val
          (principalToRayRestrictedProduct n u'.val (e v).val)).toAdd :=
      (localRayFactorOrder_principalToRayRestrictedProduct n u'.val (e v).val).symm
    _ = (localRayFactorOrder m v.val
        (principalToRayRestrictedProduct m u.val v.val)).toAdd :=
      (congrArg (fun b : RayLocalFactor n (e v).val =>
        (localRayFactorOrder n (e v).val b).toAdd) hc).trans
          (congrArg Multiplicative.toAdd
            (semilocalRayFactorEquiv_order m n v.val (e v).val (hzero v) (φ v)
              (principalToSemilocalRayFinite m S u v)))
    _ = v.val.ord (u.val : K) :=
      localRayFactorOrder_principalToRayRestrictedProduct m u.val v.val

/-- At selected reduced boundary places the same original residue-value-one
condition is preserved and reflected. -/
theorem semilocalUnitsWithDivisorSupportEquivOfRay_boundary_hasValue
    (u : semilocalUnitsWithDivisorSupport m S) (v : S)
    (hv : m v.val = 1) (hw : n (e v).val = 1) :
    v.val.HasValue (u.val : K) 1 ↔ (e v).val.HasValue
      ((semilocalUnitsWithDivisorSupportEquivOfRay m n S T e hzero φ ρ hfrob hunit
        hS hT hm hn u).val : K') 1 := by
  let u' := semilocalUnitsWithDivisorSupportEquivOfRay m n S T e hzero φ ρ hfrob hunit
    hS hT hm hn u
  let F := semilocalRayFactorEquiv m n v.val (e v).val (hzero v) (φ v)
  let a := principalToSemilocalRayFinite m S u v
  have hc : principalToRayRestrictedProduct n u'.val (e v).val = (F a).val :=
    (congrArg (fun b : ∀ w : T, semilocalRayFactor n w.val => (b (e v)).val)
      (semilocalUnitsWithDivisorSupportEquivOfRay_principal
        m n S T e hzero φ ρ hfrob hunit hS hT hm hn u)).trans
      (congrArg Subtype.val (semilocalRayFiniteEquiv_apply m n S T e hzero φ
        (principalToSemilocalRayFinite m S u) v))
  have hs := semilocalPrincipalArtinKernelEquiv_boundary_hasValue m hm
    ⟨u.val, u.property.1⟩ v.val hv
  have ht := semilocalPrincipalArtinKernelEquiv_boundary_hasValue n hn
    ⟨u'.val, u'.property.1⟩ (e v).val hw
  refine hs.symm.trans (Iff.trans ?_ ht)
  change a.val = 1 ↔ principalToRayRestrictedProduct n u'.val (e v).val = 1
  rw [hc]
  constructor
  · intro ha
    exact (congrArg (fun b : semilocalRayFactor m v.val => (F b).val)
      (Subtype.ext ha)).trans (congrArg Subtype.val (map_one F))
  · intro ha
    exact congrArg Subtype.val (F.injective ((Subtype.ext ha).trans (map_one F).symm))

end FiniteTransport

end FunctionField.RayClass
