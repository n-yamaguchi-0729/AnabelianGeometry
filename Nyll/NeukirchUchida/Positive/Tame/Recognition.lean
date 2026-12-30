/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Tame.Units
public import Nyll.NeukirchUchida.Positive.Tame.Difference
public import Nyll.NeukirchUchida.Positive.SeparableGalois

/-! # Recognition of inertia by expanding conjugation in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {σ τ : Gal(A/K)}
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [IsAlgClosure K A] {q p : ℕ} [Fact p.Prime] [CharP A p]

/-- In positive characteristic, every expanding pair for an odd prime
away from the characteristic detects a nontrivial inertia element.
There are no finiteness or perfectness hypotheses on the base. -/
theorem PowerPair.inertia (h : PowerPair ℓ σ τ q) (ho : Odd ℓ) (hne : ℓ ≠ p) :
    ∃ (U : ValuationSubring A) (t : U.decompositionSubgroup K),
      t ∈ U.inertiaSubgroup K ∧ t.val = τ := by
  have : CompactSpace Gal(A/K) := (separableGalois K A).symm.toHomeomorph.compactSpace
  have : NeZero (ℓ : A) := ⟨fun he ↦ hne
    ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hℓ.out).mp
      ((CharP.cast_eq_zero_iff A p ℓ).mp he)).symm⟩
  obtain ⟨U, hU⟩ := h.unit_valuation ho hne
  obtain ⟨t, ht, e⟩ := inertia_of_units h.primary (h.fixes ho) hU
  exact ⟨U, t, ht, e⟩

variable {L B : Type*} [Field L] [Field B] [Algebra L B] [IsAlgClosure L B] [CharP B p]

omit [IsAlgClosure K A] [CharP A p] in
/-- Transport uses only the group isomorphism and the characteristic
of the target. The source need not come with a valuation. -/
theorem PowerPair.transport (h : PowerPair ℓ σ τ q)
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ) (hne : ℓ ≠ p) :
    ∃ (W : ValuationSubring B) (t : W.decompositionSubgroup L),
      t ∈ W.inertiaSubgroup L ∧ t.val = φ τ :=
  (h.map φ).inertia ho hne

end Nyll.NeukirchUchida.Positive
