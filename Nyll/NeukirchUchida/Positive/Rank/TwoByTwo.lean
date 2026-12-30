/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.SupportAnchor
public import Nyll.NeukirchUchida.Positive.Rank.TwoFunctions

/-! # Pair tests for functions and divisors simultaneously -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "Divs" k:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial k (U.comap (algebraMap F E))}
local notation "w" u:max => (Subtype.val (divisorialEquiv k l φ u) : ValuationSubring B)

variable (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p] {d : ℕ}
    (hd : Algebra.trdeg k K = ↑(d + 2 : ℕ))
    (f : ∀ u : Divs k K A,
      ResidueField (divisorialEquiv k l φ u).val ≃+* ResidueField u.val)
    (hf : ∀ u : Divs k K A, RealizesResidue φ u.val (divisorialEquiv k l φ u).val (f u))

include hd hf in
/-- Apart from the pole sets, interpolation only needs two
functions and two places at a time. The first place remains fixed.
The two functions and the common Frobenius shift at the other
place may all be chosen afresh at each test. -/
theorem realization_iff_two_by_two (v : Divs k K A) :
    (∃ e : B ≃+* A, ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ b c, AperiodicResidue p (w v) b → AperiodicResidue p (w v) c →
        ∀ u : Divs k K A, ∃ a d : A,
          (∀ z : Divs k K A, b ∈ w z ↔ a ∈ z.val) ∧
          (∀ z : Divs k K A, c ∈ w z ↔ d ∈ z.val) ∧
          MatchesReduction p (f v) b a 0 0 ∧ MatchesReduction p (f v) c d 0 0 ∧
          ∃ i j, MatchesReduction p (f u) b a i j ∧ MatchesReduction p (f u) c d i j := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  rw [realization_iff_two_functions k l φ p hd f hf v]
  constructor
  · intro h b c hb hc u
    obtain ⟨a, d, ha, hd', h'⟩ := normalize_pair f v (h b c hb hc)
    refine ⟨a, d, fun z ↦ ?_, fun z ↦ ?_, ha, hd', h' u⟩
    · obtain ⟨_, _, ht, _⟩ := h' z
      exact ht.1
    obtain ⟨_, _, _, ht⟩ := h' z
    exact ht.1
  intro h b c hb hc
  let _ : Algebra k A := ((algebraMap K A).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨a, d, ha, hd', hb', hc', _⟩ := h b c hb hc v
  refine ⟨a, d, fun u ↦ ?_⟩
  obtain ⟨x, y, hx, hy, hx', hy', hxy⟩ := h b c hb hc u
  have h₁ : a = x := unique_of_support (K := K) k hb hb' hx' fun U hu hz ↦
    (hx ⟨U, hu⟩).mp ((ha ⟨U, hu⟩).mpr hz)
  have h₂ : d = y := unique_of_support (K := K) k hc hc' hy' fun U hu hz ↦
    (hy ⟨U, hu⟩).mp ((hd' ⟨U, hu⟩).mpr hz)
  rw [h₁, h₂]
  exact hxy

end Nyll.NeukirchUchida.Positive
