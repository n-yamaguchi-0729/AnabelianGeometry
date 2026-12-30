/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Radical

/-!
# Translated embeddings between finite levels

The subgroup condition simultaneously handles shrinking and conjugating.
-/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida

open IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]

/-- An ambient automorphism restricts to an embedding of fixed fields. -/
def levelMap (H J : Subgroup Gal(A/K)) (g : Gal(A/K))
    (h : ∀ t ∈ H, g⁻¹ * t * g ∈ J) : fixedField J →+* fixedField H :=
  (g.toRingEquiv.toRingHom.comp (fixedField J).val.toRingHom).codRestrict _ fun x ↦ by
    refine (mem_fixedField_iff _ _).mpr fun t ht ↦ ?_
    have hx := (mem_fixedField_iff J x).mp x.property _ (h t ht)
    change t (g x) = g x
    simpa only [← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul] using congrArg g hx

/-- Transport the subgroup condition across a prescribed group isomorphism. -/
theorem conjugate_mem_map (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {H J : OpenSubgroup Gal(A/K)}
    (g : Gal(A/K)) (h : ∀ t ∈ H, g⁻¹ * t * g ∈ J) :
    ∀ t ∈ H.toSubgroup.map φ.toMulEquiv.toMonoidHom,
      (φ g)⁻¹ * t * φ g ∈ J.toSubgroup.map φ.toMulEquiv.toMonoidHom := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, h t ht, show φ (g⁻¹ * t * g) = _ by rw [map_mul, map_mul, map_inv]; rfl⟩

/-- Shrink a level so both the inclusion and the translate by g land in it
on the Galois side. -/
theorem exists_common_subgroup (J : OpenSubgroup Gal(A/K)) (g : Gal(A/K)) :
    ∃ H : OpenSubgroup Gal(A/K), H ≤ J ∧ ∀ t ∈ H, g⁻¹ * t * g ∈ J := by
  let C := J.comap (MulAut.conj g⁻¹).toMonoidHom (IsTopologicalGroup.continuous_conj g⁻¹)
  refine ⟨J ⊓ C, inf_le_left, fun t ht ↦ ?_⟩
  have h : g⁻¹ * t * (g⁻¹)⁻¹ ∈ J := ht.2
  rwa [inv_inv] at h

end Nyll.NeukirchUchida
