/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Infinite

/-! # Natural powers of Frobenius in the Krull topology -/

public section

universe u v

open FiniteField

namespace GaloisCohomology

/-- Every open set of the Galois group of an algebraic extension of a finite field
contains a nonnegative power of Frobenius, provided that the set is nonempty. -/
theorem denseRange_frobenius_pow (k : Type u) [Field k] [Fintype k]
    (L : Type v) [Field L] [Algebra k L] [Normal k L] :
    DenseRange fun n : ℕ ↦ frobeniusAlgEquivOfAlgebraic k L ^ n := by
  intro g
  rw [mem_closure_iff]
  intro W hW hg
  let V := (fun h ↦ g * h) ⁻¹' W
  have hv : IsOpen V := hW.preimage (continuous_const.mul continuous_id)
  have h1 : 1 ∈ V := show g * 1 ∈ W from (mul_one g).symm ▸ hg
  obtain ⟨E, hE, hN, he⟩ := (krullTopology_mem_nhds_one_iff_of_normal k L _).mp
    (hv.mem_nhds h1)
  have : Finite E := Module.finite_of_finite k
  obtain ⟨n, hn⟩ :=
    (bijective_frobeniusAlgEquivOfAlgebraic_pow k E).surjective (g.restrictNormal E)
  let a := frobeniusAlgEquivOfAlgebraic k L ^ n.val
  refine ⟨a, ?_, n.val, rfl⟩
  have ha : g⁻¹ * a ∈ E.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
    intro x hx
    change g.symm (a x) = x
    apply g.symm_apply_eq.mpr
    have h := AlgEquiv.restrictNormal_commutes g E (⟨x, hx⟩ : E)
    rw [← hn, AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow] at h
    unfold a
    rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate]
    exact h
  have hmem : g * (g⁻¹ * a) ∈ W := he ha
  rwa [mul_inv_cancel_left] at hmem

end GaloisCohomology
