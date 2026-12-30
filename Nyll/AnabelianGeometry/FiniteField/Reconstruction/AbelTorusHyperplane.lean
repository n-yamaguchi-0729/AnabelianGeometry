/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusForms
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Ring

/-! # Translations of a hyperplane modulo common scalars -/

@[expose] public section

namespace AlgebraicCurve.Modulus

variable {K I A : Type*} [Field K] [CommGroup A] (q : (I → Kˣ) →* A)
  (hq : ∀ z, q z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c)

/-- Classes of tuples of nonzero scalars in a linear hyperplane. -/
def torusSlice (l : (I → K) →ₗ[K] K) : Set A :=
  {t | ∃ u : I → Kˣ, q u = t ∧ l (fun i => (u i : K)) = 0}

include hq in
theorem torus_eq_iff (z u : I → Kˣ) :
    q z = q u ↔ ∃ c : Kˣ, ∀ i, z i = c * u i := by
  rw [← div_eq_one, ← map_div, hq]
  simp only [Pi.div_apply, div_eq_iff_eq_mul]

variable (l : (I → K) →ₗ[K] K)

include hq in
/-- The defining equation is homogeneous, so every representative can be tested. -/
theorem mem_torusSlice_iff (z : I → Kˣ) :
    q z ∈ torusSlice q l ↔ l (fun i => (z i : K)) = 0 := by
  refine ⟨?_, fun h => ⟨z, rfl, h⟩⟩
  rintro ⟨u, hu, h⟩
  obtain ⟨c, hc⟩ := (torus_eq_iff q hq z u).mp hu.symm
  have he : (fun i => (z i : K)) = (c : K) • (fun i => (u i : K)) := by
    funext i
    exact congrArg Units.val (hc i)
  rw [he, map_smul, h, smul_zero]

variable [DecidableEq I]

/-- The coordinate subgroup homomorphism indexed by a puncture. -/
def torusAxis (i : I) : Kˣ →* A :=
  q.comp (MonoidHom.mulSingle (fun _ : I => Kˣ) i)

private theorem torusAxis_evaluation (i : I) (a : Kˣ) (u : I → Kˣ) :
    l (fun j => (((Pi.mulSingle i a : I → Kˣ) * u) j : K)) =
      l (fun j => (u j : K)) + ((a : K) - 1) * (u i : K) * l (Pi.single i 1) := by
  have h : (fun j => (((Pi.mulSingle i a : I → Kˣ) * u) j : K)) =
      (fun j => (u j : K)) + (((a : K) - 1) * (u i : K)) • (Pi.single i 1 : I → K) := by
    funext j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Units.val_mul]
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.mulSingle_eq_same, Pi.single_eq_same]
      ring
    · rw [Pi.mulSingle_eq_of_ne hj, Pi.single_eq_of_ne hj, Units.val_one, one_mul,
        mul_zero, add_zero]
  rw [h, map_add, map_smul, smul_eq_mul]

include hq in
/-- A nonidentity element on the axis with nonzero coefficient
takes every point of the open hyperplane outside it. -/
theorem torusAxis_mul_notMem (i : I) (hi : l (Pi.single i 1) ≠ 0)
    {a : Kˣ} (ha : a ≠ 1) {x : A} (hx : x ∈ torusSlice q l) :
    torusAxis q i a * x ∉ torusSlice q l := by
  obtain ⟨u, rfl, hu⟩ := hx
  change q (Pi.mulSingle i a) * q u ∉ torusSlice q l
  rw [← map_mul, mem_torusSlice_iff q hq, torusAxis_evaluation, hu, zero_add]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h => ha (Units.ext h))) (u i).ne_zero) hi

/-- The axis of a zero coefficient preserves the open hyperplane. -/
theorem torusAxis_mul_mem (i : I) (hi : l (Pi.single i 1) = 0)
    (a : Kˣ) {x : A} (hx : x ∈ torusSlice q l) :
    torusAxis q i a * x ∈ torusSlice q l := by
  obtain ⟨u, rfl, hu⟩ := hx
  refine ⟨(Pi.mulSingle i a : I → Kˣ) * u, map_mul q _ _, ?_⟩
  rw [torusAxis_evaluation, hu, hi, mul_zero, add_zero]

end AlgebraicCurve.Modulus
