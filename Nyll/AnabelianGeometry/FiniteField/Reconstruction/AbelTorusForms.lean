/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring

/-! # Two hyperplane equations in the open torus -/

public section

namespace AlgebraicCurve.Modulus

variable {K I : Type*} [Field K] [DecidableEq I] (l : (I → K) →ₗ[K] K)

/-- A coordinate direction normalized to have prescribed value one. -/
private theorem exists_normalized_vector (i : I) (hi : l (Pi.single i 1) ≠ 0)
    (t : I → K) :
    ∃ x : I → K, l x = 1 ∧ l (t * x) = t i ∧ x i ≠ 0 ∧ ∀ j, j ≠ i → x j = 0 := by
  let u := (l (Pi.single i 1))⁻¹
  let x := u • (Pi.single i (1 : K) : I → K)
  have hx : l x = 1 := by
    unfold x u
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hi]
  have hz (j : I) (hj : j ≠ i) : x j = 0 := by
    unfold x
    rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
  refine ⟨x, hx, ?_, ?_, hz⟩
  · have ht : t * x = t i • x := by
      funext j
      rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne j i with rfl | h
      · rfl
      · rw [hz _ h, mul_zero, mul_zero]
    rw [ht, map_smul, hx, smul_eq_mul, mul_one]
  · unfold x
    rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact inv_ne_zero hi

variable [Infinite K] [Finite I]

/-- Unless the multiplier is constant away from one coordinate, the
hyperplane and its translate have a common point with every entry nonzero. -/
theorem exists_unit_tuple_of_nonconstant_away
    (hl : ∀ i, l (Pi.single i 1) ≠ 0) (z : I → Kˣ)
    (hz : ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ z j ≠ z k) :
    ∃ u : I → Kˣ, l (fun i => (u i : K)) = 0 ∧ l (fun i => ((z * u) i : K)) = 0 := by
  let t := fun i => (z i : K)
  let m := l.comp (LinearMap.mul K (I → K) t)
  let V := LinearMap.ker l ⊓ LinearMap.ker m
  let p (i : I) : Module.Dual K (I → K) := LinearMap.proj i
  have h : ∀ i, ∃ x ∈ V, p i x ≠ 0 := by
    intro i
    obtain ⟨j, k, hj, hk, hjk⟩ := hz i
    obtain ⟨a, ha, ha', ha₀, -⟩ := exists_normalized_vector l i (hl i) t
    obtain ⟨b, hb, hb', -, hb₀⟩ := exists_normalized_vector l j (hl j) t
    obtain ⟨c, hc, hc', -, hc₀⟩ := exists_normalized_vector l k (hl k) t
    let x := (t j - t k) • a + (t k - t i) • b + (t i - t j) • c
    refine ⟨x, ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩, ?_⟩
    · simp only [x, map_add, map_smul, ha, hb, hc, smul_eq_mul]
      ring
    · have ma : m a = t i := ha'
      have mb : m b = t j := hb'
      have mc : m c = t k := hc'
      simp only [x, map_add, map_smul, ma, mb, mc, smul_eq_mul]
      ring
    · change x i ≠ 0
      simp only [x, Pi.add_apply, Pi.smul_apply, hb₀ i hj.symm, hc₀ i hk.symm,
        smul_zero, add_zero]
      rw [smul_eq_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (fun he => hjk (Units.ext he))) ha₀
  obtain ⟨x, hx, hn⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists V p h
  exact ⟨fun i => Units.mk0 (x i) (hn i), hx.1, hx.2⟩

/-- A translation preserving a hyperplane must have the same
multiplier on every coordinate with nonzero coefficient. -/
theorem eq_of_preserves_unit_hyperplane (h1 : l 1 = 0) (z : I → Kˣ)
    (hz : ∀ u : I → Kˣ, l (fun i => (u i : K)) = 0 → l (fun i => ((z * u) i : K)) = 0)
    {i j : I} (hi : l (Pi.single i 1) ≠ 0) (hj : l (Pi.single j 1) ≠ 0) : z i = z j := by
  by_contra h
  let t := fun i => (z i : K)
  let m := l.comp (LinearMap.mul K (I → K) t)
  let p : Option I → Module.Dual K (I → K) := fun v => v.elim m (fun a => LinearMap.proj a)
  have hex : ∀ v, ∃ x ∈ LinearMap.ker l, p v x ≠ 0 := by
    rintro (_ | a)
    · obtain ⟨x, hx, hx', -, -⟩ := exists_normalized_vector l i hi t
      obtain ⟨y, hy, hy', -, -⟩ := exists_normalized_vector l j hj t
      refine ⟨x - y, LinearMap.mem_ker.mpr (by rw [map_sub, hx, hy, sub_self]), ?_⟩
      change m (x - y) ≠ 0
      rw [map_sub, show m x = t i from hx', show m y = t j from hy']
      exact sub_ne_zero.mpr (fun he => h (Units.ext he))
    · exact ⟨1, h1, one_ne_zero⟩
  obtain ⟨x, hx, hn⟩ :=
    Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (LinearMap.ker l) p hex
  exact hn none (hz (fun i => Units.mk0 (x i) (hn (some i))) hx)

end AlgebraicCurve.Modulus
