/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.Intrinsic
public import Nyll.NeukirchUchida.NumberField

/-! # Agreement of the arithmetic projections for arbitrary finite type fields -/

public section

namespace Nyll.NeukirchUchida.Horizontal

variable {K A L B Ω : Type*} [Field K] [Field A] [Field L] [Field B]
    [Algebra K A] [Algebra L B] [CharZero K] [CharZero L]
    [Algebra.EssFiniteType ℚ K] [Algebra.EssFiniteType ℚ L]
    [IsAlgClosure K A] [IsAlgClosure L B]
    [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (i : Ω →+* A) (j : Ω →+* B)
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- The arithmetic quotient is functorial up to one choice of the
identification of the algebraic constants. -/
theorem align_constants : ∃ s : Ω ≃+* Ω, Aligned φ i (j.comp s.toRingHom) := by
  have : IsAlgClosure (constantField K i) Ω := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  have : IsAlgClosure (constantField L j) Ω := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  exact aligned_of_geometric_kernel i j φ (pointed_numberField _ _ _ _)
    (geometric_kernel_iff i j φ)

/-- In particular, all Kummer coefficient groups can be identified at once. -/
theorem exists_aligned (j : Ω →+* B) (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    ∃ i : Ω →+* A, Aligned φ i j := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  let i := (IsAlgClosed.lift : Ω →ₐ[ℚ] A).toRingHom
  obtain ⟨s, h⟩ := align_constants j i φ.symm
  refine ⟨i.comp s.toRingHom, fun g x ↦ ?_⟩
  obtain ⟨y, h₁, h₂⟩ := h (φ g) x
  rw [φ.symm_apply_apply] at h₂
  exact ⟨y, h₂, h₁⟩

end Nyll.NeukirchUchida.Horizontal
