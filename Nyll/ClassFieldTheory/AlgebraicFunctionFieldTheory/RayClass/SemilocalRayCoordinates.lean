/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.PrincipalRayKernel
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayProduct
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayReciprocity
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-!
# Coordinates of the original semilocal ray subgroup

The original semilocal condition restricts a boundary coordinate to the
existing ordinary-unit subgroup and leaves each interior coordinate free.
The restricted product of these allowed subgroups is the original semilocal
ray subgroup. Both directions retain the same literal local coordinates.

This supplies the coordinate domain for transporting boundary unit maps and
interior orders without extending a boundary unit map to the whole local
factor or selecting a uniformizer.
-/

@[expose] public section

open AlgebraicCurve Filter
open scoped RestrictedProduct

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The allowed coordinate subgroup of the original semilocal ray product:
ordinary units at a boundary place, with no restriction away from it. -/
def semilocalRayFactor (m : Modulus k K) (v : Place k K) :
    Subgroup (RayLocalFactor m v) where
  carrier := {a | v ∈ m.support → a ∈ localRayFactorUnits m v}
  one_mem' := fun _ => (localRayFactorUnits m v).one_mem
  mul_mem' := fun ha hb hv => (localRayFactorUnits m v).mul_mem (ha hv) (hb hv)
  inv_mem' := fun ha hv => (localRayFactorUnits m v).inv_mem (ha hv)

/-- The restricted product of the allowed local subgroups is exactly the
original semilocal subgroup, with the original finite-support condition. -/
noncomputable def semilocalCoordinatesEquiv (m : Modulus k K) :
    (Πʳ v, [semilocalRayFactor m v,
      (⊥ : Subgroup (semilocalRayFactor m v))]) ≃* semilocalRaySubgroup m := by
  let inc : (Πʳ v, [semilocalRayFactor m v,
      (⊥ : Subgroup (semilocalRayFactor m v))]) →* RayRestrictedProduct m :=
    RestrictedProduct.mapAlongMonoidHom
      (fun v => semilocalRayFactor m v) (RayLocalFactor m)
      id Filter.tendsto_id (fun v => (semilocalRayFactor m v).subtype)
      (Filter.Eventually.of_forall (fun v a ha => by
        have ha' : a = 1 := Subgroup.mem_bot.mp ha
        exact Subgroup.mem_bot.mpr
          ((congrArg (semilocalRayFactor m v).subtype ha').trans
            (map_one (semilocalRayFactor m v).subtype))))
  exact
    { toFun := fun a => ⟨inc a, fun v hv => (a v).property hv⟩
      invFun := fun a => ⟨fun v => ⟨a.val v, a.property v⟩, by
        filter_upwards [a.val.property] with v hv
        exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hv))⟩
      left_inv := fun a => by
        apply RestrictedProduct.ext
        intro v
        apply Subtype.ext
        rfl
      right_inv := fun a => by
        apply Subtype.ext
        apply RestrictedProduct.ext
        intro v
        rfl
      map_mul' := fun a b => by
        apply Subtype.ext
        exact map_mul inc a b }

/-- The forward coordinate map is the original subgroup inclusion. -/
theorem semilocalCoordinatesEquiv_apply (m : Modulus k K)
    (a : Πʳ v, [semilocalRayFactor m v,
      (⊥ : Subgroup (semilocalRayFactor m v))]) (v : Place k K) :
    (semilocalCoordinatesEquiv m a).val v = (a v).val := rfl

/-- The inverse coordinate map retains the original local ray class. -/
theorem semilocalCoordinatesEquiv_symm_apply (m : Modulus k K)
    (a : semilocalRaySubgroup m) (v : Place k K) :
    (((semilocalCoordinatesEquiv m).symm a) v).val = a.val v := rfl

end FunctionField.RayClass
