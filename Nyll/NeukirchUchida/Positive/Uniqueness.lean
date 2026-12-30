/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Centralizer
public import Nyll.NeukirchUchida.Conjugation

/-! # Exact ambiguity of a realization in positive characteristic -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]

/-- Two maps agree up to an integral power of Frobenius. On perfect
fields, using two nonnegative exponents represents the action of ℤ. -/
def frobeniusSetoid (p : ℕ) (B A : Type*) [Field B] [Field A] : Setoid (B ≃+* A) where
  r e f := ∃ i j : ℕ, ∀ b : B, e b ^ p ^ i = f b ^ p ^ j
  iseqv := by
    refine ⟨fun e ↦ ⟨0, 0, fun _ ↦ rfl⟩, ?_, ?_⟩
    · rintro e f ⟨i, j, h⟩
      exact ⟨j, i, fun x ↦ (h x).symm⟩
    rintro e f g ⟨i, j, h⟩ ⟨k, l, h'⟩
    refine ⟨i + k, l + j, fun b ↦ ?_⟩
    rw [pow_add, pow_add, pow_mul, pow_mul, h, ← h', pow_right_comm]

variable [Algebra K A] [Algebra L B] {p : ℕ} [Fact p.Prime]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {e f : B ≃+* A}

/-- Composing with any integral Frobenius power preserves the conjugation formula. -/
theorem realization_of_frobenius [CharP A p]
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x)))
    (h : (frobeniusSetoid p B A).r e f) (g : Gal(A/K)) (x : B) :
    φ g x = f.symm (g (f x)) := by
  obtain ⟨i, j, h⟩ := h
  apply f.eq_symm_apply.mpr
  apply iterateFrobenius_inj A p j
  rw [iterateFrobenius_def, iterateFrobenius_def, ← h, ← map_pow g, ← h, map_pow, he,
    e.apply_symm_apply]

variable {k : Type*} [Field k] [Finite k] [CharP k p] [Algebra k K]
    [Algebra.EssFiniteType k K] [Infinite K] [IsAlgClosure K A]

include k in
/-- The full fiber of the map from isomorphisms of closures to the specified
Galois isomorphism is a single Frobenius orbit whenever it is nonempty. -/
theorem realization_iff_frobenius
    (he : ∀ (g : Gal(A/K)) (x : B), φ g x = e.symm (g (e x))) :
    (∀ (g : Gal(A/K)) (x : B), φ g x = f.symm (g (f x))) ↔
      (frobeniusSetoid p B A).r e f := by
  have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  refine ⟨fun hf ↦ ?_, realization_of_frobenius φ he⟩
  have hc (g : Gal(A/K)) (u : A) :
      (f.symm.trans e) (g u) = g ((f.symm.trans e) u) := by
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ← e.eq_symm_apply, ← he, hf,
      f.apply_symm_apply]
  obtain ⟨i, j, hij⟩ := centralizer_frobenius (k := k) (p := p) _ hc
  exact ⟨i, j, fun b ↦ by simpa only [RingEquiv.trans_apply, f.symm_apply_apply] using hij (f b)⟩

end Nyll.NeukirchUchida.Positive
