/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorEquivalence
public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.Interpolation

/-! # Finite tests for interpolation at corresponding divisors -/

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

/-- On every finite set of divisors, interpolation is automatic, even
for arbitrary residue maps and with exact agreement on the pole set.
The choice of a simultaneous representative can depend on the test set. -/
theorem finite_residue_tests
    (r : ∀ u : Divs k K A, ResidueField (w u) → ResidueField u.val)
    (b : B) (s : Set (Divs k K A)) (hs : s.Finite) :
    ∃ a : A, ∀ u ∈ s, (a ∈ u.val ↔ b ∈ w u) ∧
      ∀ (ha : a ∈ u.val) (hb : b ∈ w u),
        residue u.val ⟨a, ha⟩ = r u (residue (w u) ⟨b, hb⟩) := by
  have : Finite s := hs.to_subtype
  let V : s → ValuationSubring A := fun u ↦ u.val.val
  have hv (u : s) : IsCoatom (V u) := u.val.property.coatom
  have hle (u v : s) (h : V u ≤ V v) : u = v := by
    apply Subtype.ext
    apply Subtype.ext
    exact Rigid.coarsening_unique (hv u) (hv v) le_rfl h
  obtain ⟨a, ha⟩ := ValuationSubring.exists_forall_poles_and_residues V
    (fun u ↦ (hv u).1) hle (fun u ↦ b ∈ w u.val)
    (fun u hb ↦ r u.val (residue (w u.val) ⟨b, hb⟩))
  exact ⟨a, fun u hu ↦ ha ⟨u, hu⟩⟩

end Nyll.NeukirchUchida.Positive
