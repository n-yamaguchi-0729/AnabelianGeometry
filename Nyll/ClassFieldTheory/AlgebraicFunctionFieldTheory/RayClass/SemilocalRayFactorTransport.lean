/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayProduct
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayCoordinates
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Finsupp.Defs

/-!
# Transport of the original allowed semilocal coordinates

An interior coordinate is determined by its original integer order. A boundary
coordinate is an ordinary-unit class. Consequently a unit-class equivalence at
the boundary and preservation of the zero-modulus condition suffice to transport
the allowed coordinate. No equivalence of whole boundary local factors is used.
-/

@[expose] public section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k : Type*} {K : Type*} [Field k] [Field K] [Algebra k K]

/-- Away from the modulus the allowed coordinate is the whole original factor. -/
theorem semilocalRayFactor_eq_top (m : Modulus k K) (v : Place k K) (hv : m v = 0) :
    semilocalRayFactor m v = ⊤ := by
  apply Subgroup.ext
  intro a
  constructor
  · intro _
    exact Subgroup.mem_top a
  · intro _ hmem
    exact False.elim ((Finsupp.mem_support_iff.mp hmem) hv)

/-- At the boundary the allowed coordinate is the original ordinary-unit subgroup. -/
theorem semilocalRayFactor_eq_units (m : Modulus k K) (v : Place k K) (hv : m v ≠ 0) :
    semilocalRayFactor m v = localRayFactorUnits m v := by
  apply Subgroup.ext
  intro a
  exact ⟨fun h => h (Finsupp.mem_support_iff.mpr hv), fun h _ => h⟩

/-- The interior allowed coordinate has its canonical original integer order. -/
noncomputable def semilocalRayFactorOrderEquiv (m : Modulus k K)
    (v : Place k K) (hv : m v = 0) :
    semilocalRayFactor m v ≃* Multiplicative ℤ :=
  (MulEquiv.subgroupCongr (semilocalRayFactor_eq_top m v hv)).trans
    (Subgroup.topEquiv.trans (unramifiedLocalRayFactorEquiv m v hv))

/-- The interior equivalence evaluates to the existing normalized order. -/
theorem semilocalRayFactorOrderEquiv_apply (m : Modulus k K)
    (v : Place k K) (hv : m v = 0) (a : semilocalRayFactor m v) :
    semilocalRayFactorOrderEquiv m v hv a = localRayFactorOrder m v a.val := rfl

variable {k' : Type*} {K' : Type*} [Field k'] [Field K'] [Algebra k' K']

/-- Transport an allowed coordinate using original orders in the interior
and a supplied equivalence of ordinary-unit classes at the boundary. -/
noncomputable def semilocalRayFactorEquiv
    (m : Modulus k K) (n : Modulus k' K') (v : Place k K) (w : Place k' K')
    (hzero : m v = 0 ↔ n w = 0)
    (φ : m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n w) :
    semilocalRayFactor m v ≃* semilocalRayFactor n w :=
  if hv : m v = 0 then
    (semilocalRayFactorOrderEquiv m v hv).trans
      (semilocalRayFactorOrderEquiv n w (hzero.mp hv)).symm
  else
    (MulEquiv.subgroupCongr (semilocalRayFactor_eq_units m v hv)).trans
      ((φ hv).trans
        (MulEquiv.subgroupCongr
          (semilocalRayFactor_eq_units n w (fun hn => hv (hzero.mpr hn))).symm))

/-- Boundary transport is precisely the supplied map on the same unit classes. -/
theorem semilocalRayFactorEquiv_boundary
    (m : Modulus k K) (n : Modulus k' K') (v : Place k K) (w : Place k' K')
    (hzero : m v = 0 ↔ n w = 0)
    (φ : m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n w)
    (hv : m v ≠ 0) (a : semilocalRayFactor m v) :
    (semilocalRayFactorEquiv m n v w hzero φ a).val =
      (φ hv ⟨a.val, a.property (Finsupp.mem_support_iff.mpr hv)⟩).val := by
  rw [semilocalRayFactorEquiv, dite_eq_right hv]
  rfl

/-- Transport preserves the original normalized order at every coordinate. -/
theorem semilocalRayFactorEquiv_order
    (m : Modulus k K) (n : Modulus k' K') (v : Place k K) (w : Place k' K')
    (hzero : m v = 0 ↔ n w = 0)
    (φ : m v ≠ 0 → localRayFactorUnits m v ≃* localRayFactorUnits n w)
    (a : semilocalRayFactor m v) :
    localRayFactorOrder n w (semilocalRayFactorEquiv m n v w hzero φ a).val =
      localRayFactorOrder m v a.val := by
  by_cases hv : m v = 0
  · rw [semilocalRayFactorEquiv, dite_eq_left hv]
    let E := semilocalRayFactorOrderEquiv m v hv
    let E' := semilocalRayFactorOrderEquiv n w (hzero.mp hv)
    exact (semilocalRayFactorOrderEquiv_apply n w (hzero.mp hv) (E'.symm (E a))).symm.trans
      ((E'.apply_symm_apply (E a)).trans (semilocalRayFactorOrderEquiv_apply m v hv a))
  · have hn : n w ≠ 0 := fun h => hv (hzero.mpr h)
    have ha : localRayFactorOrder m v a.val = 1 :=
      (localRayFactorOrder_eq_one_iff m v a.val).mpr
        (a.property (Finsupp.mem_support_iff.mpr hv))
    have hb : localRayFactorOrder n w
        (semilocalRayFactorEquiv m n v w hzero φ a).val = 1 :=
      (localRayFactorOrder_eq_one_iff n w _).mpr
        ((semilocalRayFactorEquiv m n v w hzero φ a).property
          (Finsupp.mem_support_iff.mpr hn))
    exact hb.trans ha.symm

end FunctionField.RayClass
