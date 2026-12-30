/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorAction

/-! # Conjugation of valuations under an isomorphism of closures -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] (e : B ≃+* A)

/-- Transport of valuation rings by pullback is an order isomorphism. -/
def pullbackOrder : ValuationSubring A ≃o ValuationSubring B where
  toFun U := U.comap e.toRingHom
  invFun W := W.comap e.symm.toRingHom
  left_inv U := by
    apply SetLike.ext
    intro x
    change e (e.symm x) ∈ U ↔ x ∈ U
    rw [e.apply_symm_apply]
  right_inv W := by
    apply SetLike.ext
    intro y
    change e.symm (e y) ∈ W ↔ y ∈ W
    rw [e.symm_apply_apply]
  map_rel_iff' := by
    intro U V
    refine ⟨fun h a ha ↦ ?_, fun h _ h' ↦ h h'⟩
    obtain ⟨b, rfl⟩ := e.surjective a
    exact h (show b ∈ U.comap e.toRingHom from ha)

/-- Pullback carries an inverse translate to the corresponding
inverse translate under a pair of conjugate automorphisms. -/
theorem pullback_inv_smul (U : ValuationSubring A) (g : Gal(A/K)) (t : Gal(B/L))
    (h : ∀ b : B, t b = e.symm (g (e b))) :
    (g⁻¹ • U).comap e.toRingHom = t⁻¹ • U.comap e.toRingHom := by
  apply SetLike.ext
  intro b
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_inv_pointwise_smul_iff]
  change g (e b) ∈ U ↔ e (t b) ∈ U
  rw [h, e.apply_symm_apply]

/-- A pair of conjugate automorphisms stabilize corresponding
valuation rings simultaneously. -/
theorem pullback_decomposition (U : ValuationSubring A) (g : Gal(A/K)) (t : Gal(B/L))
    (h : ∀ b : B, t b = e.symm (g (e b))) :
    g ∈ U.decompositionSubgroup K ↔ t ∈ (U.comap e.toRingHom).decompositionSubgroup L := by
  rw [← Subgroup.inv_mem_iff, MulAction.mem_stabilizer_iff,
    ← Subgroup.inv_mem_iff (x := t), MulAction.mem_stabilizer_iff, ← pullback_inv_smul e U g t h]
  exact ((pullbackOrder e).injective.eq_iff).symm

end Nyll.NeukirchUchida.Positive
