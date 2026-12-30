/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.SeparableEmbeddings
public import Nyll.NeukirchUchida.Positive.Rank.MatchedEmbeddings
public import Nyll.NeukirchUchida.Positive.FiniteFixedTests

/-! # Recognition by embeddings between cofinal matched fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open GaloisLevel

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "S" => separableClosure K A
local notation "T" => separableClosure L B
local notation "I" => FiniteGaloisIntermediateField K S
local notation "J" => FiniteGaloisIntermediateField L T

include k l in
/-- A finite extension on each side and an embedding in one direction
suffice. Only the induced finite group isomorphism enters the test on
the embedding. There are no transition or base map requirements. -/
theorem realization_iff_matched_embeddings :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ C : J, ∃ D ≥ C, ∃ (E : I)
        (m : Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ) E D)
        (j : D →+* E), ∀ (x : D) (σ : Gal(E/K)), m.equiv σ x = x → σ (j x) = j x := by
  rw [realization_iff_separable_embeddings k l φ]
  constructor
  · intro h C
    obtain ⟨D, hD, hi⟩ := h C
    obtain ⟨E, m⟩ := exists_match (onSeparables φ).symm D
    exact ⟨D, hD, E, m.symm, (matched_embedding_iff l φ m.symm).mp hi⟩
  intro h C
  obtain ⟨D, hD, E, m, hj⟩ := h C
  exact ⟨D, hD, (matched_embedding_iff l φ m).mpr hj⟩

include k l in
/-- Even at a single matched level the embedding may vary with the
finite list of elements being tested. -/
theorem realization_iff_finite_matched_tests :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ C : J, ∃ D ≥ C, ∃ (E : I)
        (m : Matches (K := K) (L := L) (A := S) (B := T) (onSeparables φ) E D),
        ∀ t : Set D, t.Finite → ∃ j : D →+* E,
          ∀ x ∈ t, ∀ σ : Gal(E/K), m.equiv σ x = x → σ (j x) = j x := by
  rw [realization_iff_matched_embeddings k l φ]
  constructor
  · intro h C
    obtain ⟨D, hD, E, m, j, hj⟩ := h C
    exact ⟨D, hD, E, m, fun _ _ ↦ ⟨j, fun x _ ↦ hj x⟩⟩
  intro h C
  obtain ⟨D, hD, E, m, ht⟩ := h C
  obtain ⟨t, hf, he⟩ := finite_stabilizer_tests l m.equiv
  obtain ⟨j, hj⟩ := ht t hf
  exact ⟨D, hD, E, m, j, (he j).mp hj⟩

end Nyll.NeukirchUchida.Positive
