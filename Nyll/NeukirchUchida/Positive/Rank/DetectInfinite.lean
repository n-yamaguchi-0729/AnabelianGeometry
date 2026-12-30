/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.PlacesEquiv

/-! # The absolute group of a global function field excludes finite base fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

private theorem finite_prime (K : Type*) [Field K] [Finite K] :
    ∃ p : ℕ, Fact p.Prime ∧ CharP K p := by
  obtain h | ⟨p, hp, hc⟩ := CharP.exists' K
  · have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    exact False.elim (not_finite K)
  exact ⟨p, hp, hc⟩

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (l : Type*) [Field l] [Finite l] [Algebra l L] [Algebra (RatFunc l) L]
    [IsScalarTower l (RatFunc l) L] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include l φ in
/-- A field with absolute group isomorphic to that of a global
function field is infinite. Use an expanding pair away from both
characteristics. A finite field has no proper valuation. -/
theorem infinite_of_curve_iso : Infinite K := by
  refine ⟨fun hf ↦ ?_⟩
  obtain ⟨p, hp, hc⟩ := finite_prime K
  obtain ⟨q, hq, hq'⟩ := finite_prime l
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : CharP L q := charP_of_injective_ringHom (algebraMap l L).injective q
  obtain ⟨ℓ, hl, hℓ⟩ := Nat.exists_infinite_primes (p + q + 3)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ho := hℓ.odd_of_ne_two (by omega)
  have hn : ℓ ≠ q := by omega
  obtain ⟨v⟩ := FunctionField.nonempty_place l L
  obtain ⟨w, _⟩ := curveAbove (A := B) l v
  obtain ⟨t, hi, ht, ht'⟩ := curve_witness (K := L) l hn w.property
  obtain ⟨s, r, h⟩ := (inertia_iff_pair l ho hn t.val).mp ⟨⟨_, t, hi, rfl⟩, ht', ht⟩
  obtain ⟨U, u, hu, he⟩ := h.transport φ.symm ho (show ℓ ≠ p by omega)
  have hu' : U ≠ ⊤ := proper_of_inertia hu (he.symm ▸ (h.map φ.symm).ne_one)
  have : Finite (ResidueField (⊤ : ValuationSubring K)) :=
    Finite.of_surjective (residue (⊤ : ValuationSubring K)) residue_surjective
  exact hu' (U.eq_top_of_comap_eq_top (K := K) (no_finer le_top))

end Nyll.NeukirchUchida.Positive
