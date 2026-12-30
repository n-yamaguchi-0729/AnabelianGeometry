/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Scalar extension and eigenvectors on finite free modules -/

public section

universe u v

open scoped TensorProduct

namespace LinearMap

variable {R : Type u} [CommRing R] [IsDomain R] {V : Type v}
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

private theorem exists_nonzero_eigenvector_iff_det (f : V →ₗ[R] V) (r : R) :
    (∃ v : V, v ≠ 0 ∧ f v = r • v) ↔ (f - r • LinearMap.id).det = 0 := by
  rw [det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨v, LinearMap.mem_ker.mpr (sub_eq_zero.mpr he), hv⟩
  rintro ⟨v, he, hv⟩
  exact ⟨v, hv, sub_eq_zero.mp (LinearMap.mem_ker.mp he)⟩

/-- If the eigenvalue already belongs to the original coefficient
ring, existence of a nonzero eigenvector is unchanged by injective
scalar extension to another domain. -/
theorem exists_eigenvector_baseChange_iff (f : V →ₗ[R] V) (r : R)
    (A : Type*) [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A] :
    (∃ v : A ⊗[R] V, v ≠ 0 ∧ f.baseChange A v = algebraMap R A r • v) ↔
      ∃ v : V, v ≠ 0 ∧ f v = r • v := by
  rw [exists_nonzero_eigenvector_iff_det, exists_nonzero_eigenvector_iff_det]
  have he : algebraMap R A r • (LinearMap.id : A ⊗[R] V →ₗ[A] A ⊗[R] V) =
      r • (LinearMap.id : A ⊗[R] V →ₗ[A] A ⊗[R] V) :=
    IsScalarTower.algebraMap_smul A r _
  rw [he, ← baseChange_id (R := R) (M := V) (A := A),
    ← baseChange_smul, ← baseChange_sub, det_baseChange]
  exact map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R A)

end LinearMap
