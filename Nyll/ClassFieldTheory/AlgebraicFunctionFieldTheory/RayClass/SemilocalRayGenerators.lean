/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayProduct
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayTransport
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayCoordinates
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.SemilocalRayReciprocity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Data.Set.Finite.Basic

/-!
# The original one-place generators of the semilocal ray subgroup

An allowed coordinate enters the original semilocal subgroup through the
existing one-place ray inclusion. The finite product formula for the original
restricted ray family then gives the same formula in this subgroup. Thus maps
out of it can be compared on boundary unit classes and interior coordinates.
-/

@[expose] public section

open AlgebraicCurve
open scoped BigOperators

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The existing one-place inclusion restricted to its allowed coordinate. -/
noncomputable def localRayToSemilocal (m : Modulus k K) (v : Place k K) :
    semilocalRayFactor m v →* semilocalRaySubgroup m :=
  ((localRayToRestrictedProduct m v).comp (semilocalRayFactor m v).subtype).codRestrict
    (semilocalRaySubgroup m) (fun a =>
      (localRayToRestrictedProduct_mem_semilocalRaySubgroup m v a.val).mpr a.property)

/-- The semilocal inclusion has the same original restricted ray family. -/
theorem localRayToSemilocal_coe (m : Modulus k K) (v : Place k K)
    (a : semilocalRayFactor m v) :
    (localRayToSemilocal m v a).val = localRayToRestrictedProduct m v a.val := rfl

/-- The original finite-support product formula holds in the original
semilocal subgroup, with each factor in its actual allowed subgroup. -/
theorem semilocalRay_eq_prod_local (m : Modulus k K) (a : semilocalRaySubgroup m)
    (s : Finset (Place k K)) (hs : ∀ v, v ∉ s → a.val v = 1) :
    (∏ v ∈ s, localRayToSemilocal m v ⟨a.val v, a.property v⟩) = a := by
  apply Subtype.ext
  exact (map_prod (semilocalRaySubgroup m).subtype
    (fun v => localRayToSemilocal m v ⟨a.val v, a.property v⟩) s).trans
      (restrictedRay_eq_prod_local m a.val s hs)

/-- Homomorphisms on the original semilocal subgroup are determined by
their values on its actual allowed one-place factors. -/
theorem semilocalRay_hom_ext (m : Modulus k K)
    {G : Type*} [Monoid G] (f g : semilocalRaySubgroup m →* G)
    (hlocal : ∀ v a, f (localRayToSemilocal m v a) = g (localRayToSemilocal m v a)) :
    f = g := by
  classical
  apply MonoidHom.ext
  intro a
  let s := (restrictedRay_finite_support m a.val).toFinset
  have hs (v : Place k K) (hv : v ∉ s) : a.val v = 1 := by
    by_contra hne
    exact hv ((restrictedRay_finite_support m a.val).mem_toFinset.mpr hne)
  have hp : ∀ t : Finset (Place k K),
      f (∏ v ∈ t, localRayToSemilocal m v ⟨a.val v, a.property v⟩) =
        g (∏ v ∈ t, localRayToSemilocal m v ⟨a.val v, a.property v⟩) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.prod_empty, map_one, map_one]
    | @insert v t hv ih =>
      rw [Finset.prod_insert hv, map_mul, map_mul, hlocal v, ih]
  rw [← semilocalRay_eq_prod_local m a s hs]
  exact hp s

end FunctionField.RayClass
