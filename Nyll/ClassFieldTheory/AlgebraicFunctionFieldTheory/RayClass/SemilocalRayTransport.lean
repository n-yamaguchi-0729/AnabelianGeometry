/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayCoordinates
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayFactorTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayReciprocity
public import Nyll.ProCGroups.GroupTheory.RestrictedProductTransport
public import Mathlib.Data.Finsupp.Defs

/-!
# Transport of the original semilocal ray subgroup

Boundary unit-class equivalences and the original interior order give an
equivalence of the existing semilocal subgroups. The common restricted-product
construction preserves finite support. Its coordinate formula retains the
supplied boundary maps and the normalized orders, without choosing a
uniformizer or extending a boundary map to a full local factor.
-/

@[expose] public section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K k' K' : Type*} [Field k] [Field K] [Algebra k K]
  [Field k'] [Field K'] [Algebra k' K']

/-- Assemble the original boundary unit maps and interior order maps using
the common finite-support coordinate transport. -/
noncomputable def semilocalRayEquiv
    (m : Modulus k K) (n : Modulus k' K') (e : Place k K ≃ Place k' K')
    (hzero : ∀ v, m v = 0 ↔ n (e v) = 0)
    (φ : ∀ v, m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n (e v)) :
    semilocalRaySubgroup m ≃* semilocalRaySubgroup n :=
  (semilocalCoordinatesEquiv m).symm.trans
    ((RestrictedProduct.bottomMulEquiv e
      (fun v => semilocalRayFactorEquiv m n v (e v) (hzero v) (φ v))).trans
        (semilocalCoordinatesEquiv n))

/-- Each matched coordinate is the original allowed-factor transport. -/
theorem semilocalRayEquiv_apply
    (m : Modulus k K) (n : Modulus k' K') (e : Place k K ≃ Place k' K')
    (hzero : ∀ v, m v = 0 ↔ n (e v) = 0)
    (φ : ∀ v, m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n (e v))
    (a : semilocalRaySubgroup m) (v : Place k K) :
    (semilocalRayEquiv m n e hzero φ a).val (e v) =
      (semilocalRayFactorEquiv m n v (e v) (hzero v) (φ v)
        ⟨a.val v, a.property v⟩).val := by
  exact congrArg (fun x : semilocalRayFactor n (e v) => x.val)
    (RestrictedProduct.bottomMulEquiv_apply
      (G := fun v : Place k K => semilocalRayFactor m v)
      (H := fun w : Place k' K' => semilocalRayFactor n w) e
      (fun v => semilocalRayFactorEquiv m n v (e v) (hzero v) (φ v))
      ((semilocalCoordinatesEquiv m).symm a) v)

/-- Inverting transport reads the same matched coordinate. -/
theorem semilocalRayEquiv_symm_apply
    (m : Modulus k K) (n : Modulus k' K') (e : Place k K ≃ Place k' K')
    (hzero : ∀ v, m v = 0 ↔ n (e v) = 0)
    (φ : ∀ v, m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n (e v))
    (b : semilocalRaySubgroup n) (v : Place k K) :
    ((semilocalRayEquiv m n e hzero φ).symm b).val v =
      ((semilocalRayFactorEquiv m n v (e v) (hzero v) (φ v)).symm
        ⟨b.val (e v), b.property (e v)⟩).val := rfl

/-- The boundary coordinate is exactly the supplied map on unit classes. -/
theorem semilocalRayEquiv_boundary
    (m : Modulus k K) (n : Modulus k' K') (e : Place k K ≃ Place k' K')
    (hzero : ∀ v, m v = 0 ↔ n (e v) = 0)
    (φ : ∀ v, m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n (e v))
    (a : semilocalRaySubgroup m) (v : Place k K) (hv : m v ≠ 0) :
    (semilocalRayEquiv m n e hzero φ a).val (e v) =
      (φ v hv ⟨a.val v, a.property v (Finsupp.mem_support_iff.mpr hv)⟩).val :=
  (semilocalRayEquiv_apply m n e hzero φ a v).trans
    (semilocalRayFactorEquiv_boundary m n v (e v) (hzero v) (φ v) hv
      ⟨a.val v, a.property v⟩)

/-- The original normalized order is preserved at every place. -/
theorem semilocalRayEquiv_order
    (m : Modulus k K) (n : Modulus k' K') (e : Place k K ≃ Place k' K')
    (hzero : ∀ v, m v = 0 ↔ n (e v) = 0)
    (φ : ∀ v, m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n (e v))
    (a : semilocalRaySubgroup m) (v : Place k K) :
    localRayFactorOrder n (e v) ((semilocalRayEquiv m n e hzero φ a).val (e v)) =
      localRayFactorOrder m v (a.val v) :=
  (congrArg (localRayFactorOrder n (e v))
    (semilocalRayEquiv_apply m n e hzero φ a v)).trans
      (semilocalRayFactorEquiv_order m n v (e v) (hzero v) (φ v)
        ⟨a.val v, a.property v⟩)

end FunctionField.RayClass
