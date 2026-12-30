/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Determinant

/-! # Reciprocal weights from a separating family of pairings -/

public section

universe u v

open Function

namespace LinearMap

variable {R : Type u} [CommRing R] [IsDomain R] {V : Type v} [AddCommGroup V]
    [Module R V] [Module.Free R V] [Module.Finite R V]

/-- The determinant of an endomorphism of a finite free module
annihilates its cokernel. -/
theorem det_smul_mem_range (f : V →ₗ[R] V) (x : V) : f.det • x ∈ range f := by
  let b := Module.finBasis R V
  let g := (toMatrix b b).symm (toMatrix b b f).adjugate
  have he : f.comp g = f.det • (LinearMap.id : V →ₗ[R] V) := by
    apply (toMatrix b b).injective
    rw [toMatrix_comp b b b, map_smul, toMatrix_id b, ← det_toMatrix b]
    unfold g
    rw [LinearEquiv.apply_symm_apply, Matrix.mul_adjugate]
  exact ⟨g x, LinearMap.congr_fun he x⟩

/-- A finite free module whose endomorphism acts by a common multiplier
on a separating family of pairings has reciprocal eigenvalues.
The pairing targets can vary, and the pairings need no compatibility
across levels. In particular, they may all be torsion-valued. -/
theorem exists_reciprocal_eigenvector_of_pairings
    {ι : Type*} {C : ι → Type*} [∀ i, CommGroup (C i)]
    (P : ∀ i, V → V → C i)
    (hadd : ∀ i x y z, P i x (y + z) = P i x y * P i x z)
    (hscale : ∀ i x y (c : R), P i (c • x) y = P i x (c • y))
    (hsep : ∀ x, (∀ i y, P i x y = 1) → x = 0)
    (T : V →ₗ[R] V) {r s : R} (hr : r ≠ 0)
    (hT : ∀ i x y, P i (T x) (T y) = P i ((r * s) • x) y)
    {x : V} (hx : x ≠ 0) (hTx : T x = r • x) :
    ∃ y : V, y ≠ 0 ∧ T y = s • y := by
  let f := T - s • LinearMap.id
  have he (i : ι) (v : V) : P i (r • x) (f v) = 1 := by
    have hu := hT i x v
    rw [hTx, mul_comm, mul_smul, hscale i (r • x)] at hu
    have hv : T v = f v + s • v := (sub_add_cancel (T v) (s • v)).symm
    rw [hv, hadd] at hu
    exact mul_right_cancel (hu.trans (one_mul _).symm)
  have hd : f.det = 0 := by
    by_contra hn
    apply smul_ne_zero hn (smul_ne_zero hr hx)
    apply hsep
    intro i y
    rw [hscale]
    obtain ⟨z, hz⟩ := det_smul_mem_range f y
    rw [← hz]
    exact he i z
  obtain ⟨y, hy, hy'⟩ := (ker f).ne_bot_iff.mp (det_eq_zero_iff_ker_ne_bot.mp hd)
  exact ⟨y, hy', sub_eq_zero.mp (LinearMap.mem_ker.mp hy)⟩

end LinearMap
