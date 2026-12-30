/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.LevelTransport

/-! # Translation of a lift known on an open subgroup -/

public section

namespace Nyll.NeukirchUchida

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)

/-- Comparing a lift with its translate produces an automorphism centralizing
an open subgroup. Its value at the translated point measures the failure of
the conjugation equation outside the original subgroup. -/
theorem translate_centralizes (U : OpenSubgroup Gal(A/K))
    (he : ∀ g ∈ U, ∀ b : B, φ g b = e.symm (g (e b))) (g : Gal(A/K)) :
    ∃ (J : OpenSubgroup Gal(A/K)) (σ : A ≃+* A),
      (∀ t ∈ J, ∀ x : A, σ (t x) = t (σ x)) ∧ ∀ b : B, σ (e (φ g b)) = g (e b) := by
  obtain ⟨J, hJ, hconj⟩ := exists_common_subgroup U g
  let f := (φ g).symm.toRingEquiv.trans (e.trans g.toRingEquiv)
  have h (t : Gal(A/K)) (ht : t ∈ U) (y : B) : e (φ t y) = t (e y) :=
    e.eq_symm_apply.mp (he t ht y)
  have hf (t : Gal(A/K)) (ht : t ∈ J) (y : B) : f (φ t y) = t (f y) := by
    have ha := h _ (hconj t ht) ((φ g).symm y)
    rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      (φ g).apply_symm_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at ha
    change e ((φ g).symm (φ t y)) = g.symm (t (g (e ((φ g).symm y)))) at ha
    exact g.toEquiv.eq_symm_apply.mp ha
  have hc (t : Gal(A/K)) (ht : t ∈ J) (x : A) :
      (e.symm.trans f) (t x) = t ((e.symm.trans f) x) := by
    obtain ⟨z, rfl⟩ := e.surjective x
    change f (e.symm (t (e z))) = t (f (e.symm (e z)))
    rw [← h _ (hJ ht), e.symm_apply_apply, e.symm_apply_apply, hf _ ht]
  refine ⟨J, e.symm.trans f, hc, fun b ↦ ?_⟩
  rw [RingEquiv.trans_apply, e.symm_apply_apply]
  change g (e ((φ g).symm (φ g b))) = _
  rw [(φ g).symm_apply_apply]

end Nyll.NeukirchUchida
