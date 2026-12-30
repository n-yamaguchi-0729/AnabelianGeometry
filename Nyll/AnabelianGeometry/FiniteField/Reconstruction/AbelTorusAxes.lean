/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTorusHyperplane

/-! # Detecting the boundary axes by incidence and stabilizers -/

public section

namespace AlgebraicCurve.Modulus

variable {K I A : Type*} [Field K] [CommGroup A] [DecidableEq I] [Nontrivial I]
  (q : (I → Kˣ) →* A) (hq : ∀ z, q z = 1 ↔ ∃ c : Kˣ, ∀ i, z i = c)

include hq

/-- An individual coordinate injects into the quotient by scalars when
there is at least one other coordinate. -/
theorem torusAxis_injective (i : I) : Function.Injective (torusAxis q i) := by
  intro a b h
  obtain ⟨c, hc⟩ := (torus_eq_iff q hq (Pi.mulSingle i a) (Pi.mulSingle i b)).mp h
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 := hc j
  rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hj, mul_one] at h1
  have he := hc i
  rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, ← h1, one_mul] at he
  exact he

private theorem mem_torusAxis_of_constant_away (z : I → Kˣ) (i : I)
    (hz : ∀ j k, j ≠ i → k ≠ i → z j = z k) :
    q z ∈ (torusAxis q i).range := by
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨z i / z j, ((torus_eq_iff q hq z (Pi.mulSingle i (z i / z j))).mpr ?_).symm⟩
  refine ⟨z j, fun k => ?_⟩
  rcases eq_or_ne k i with rfl | hk
  · rw [Pi.mulSingle_eq_same, mul_div_cancel]
  · rw [Pi.mulSingle_eq_of_ne hk, mul_one]
    exact hz k j hk hj

variable [Infinite K] [Finite I] (hs : Function.Surjective q) (l : (I → K) →ₗ[K] K)

include hs

/-- If all coefficients are nonzero, a translate missing the original
hyperplane must be supported on one coordinate modulo common scalars. -/
theorem exists_torusAxis_of_disjoint (hl : ∀ i, l (Pi.single i 1) ≠ 0)
    {t : A} (ht : ∀ x ∈ torusSlice q l, t * x ∉ torusSlice q l) :
    ∃ i, t ∈ (torusAxis q i).range := by
  obtain ⟨z, rfl⟩ := hs t
  by_contra! h
  have hz (i : I) : ∃ j k, j ≠ i ∧ k ≠ i ∧ z j ≠ z k := by
    by_contra! he
    exact h i (mem_torusAxis_of_constant_away q hq z i he)
  obtain ⟨u, hu, hu'⟩ := exists_unit_tuple_of_nonconstant_away l hl z hz
  exact ht (q u) ⟨u, rfl, hu⟩ ⟨z * u, map_mul q z u, hu'⟩

/-- With exactly one zero coefficient, the stabilizer of the hyperplane
is the corresponding coordinate subgroup. -/
theorem mem_torusAxis_iff_preserves (h1 : l 1 = 0) (i : I) (hi : l (Pi.single i 1) = 0)
    (hl : ∀ j, j ≠ i → l (Pi.single j 1) ≠ 0) (t : A) :
    t ∈ (torusAxis q i).range ↔ ∀ x ∈ torusSlice q l, t * x ∈ torusSlice q l := by
  constructor
  · rintro ⟨a, rfl⟩ x hx
    exact torusAxis_mul_mem q l i hi a hx
  · obtain ⟨z, rfl⟩ := hs t
    intro h
    refine mem_torusAxis_of_constant_away q hq z i fun j k hj hk =>
      eq_of_preserves_unit_hyperplane l h1 z ?_ (hl j hj) (hl k hk)
    intro u hu
    rw [← mem_torusSlice_iff q hq, map_mul]
    exact h (q u) ⟨u, rfl, hu⟩

end AlgebraicCurve.Modulus
