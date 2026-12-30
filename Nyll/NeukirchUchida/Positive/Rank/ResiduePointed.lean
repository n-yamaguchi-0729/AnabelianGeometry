/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResidueGroups
public import Nyll.NeukirchUchida.Outer

/-! # Pointed realization on the residue fields of matched valuations -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (U : ValuationSubring A) (W : ValuationSubring B)

local notation "R₁" => ResidueField (U.comap (algebraMap K A))
local notation "R₂" => ResidueField (W.comap (algebraMap L B))

/-- A lift of an isomorphism between the actual residue fields
which intertwines the actions of all corresponding decomposition
elements, before taking the quotient by inertia. -/
def RealizesResidue (e : ResidueField W ≃+* ResidueField U) : Prop :=
  (∃ τ : R₂ ≃+* R₁, ∀ x : R₂,
    e (algebraMap R₂ (ResidueField W) x) = algebraMap R₁ (ResidueField U) (τ x)) ∧
  ∀ (s : U.decompositionSubgroup K) (t : W.decompositionSubgroup L), t.val = φ s.val →
    ∀ z, e (Horizontal.residueAction L W t z) = Horizontal.residueAction K U s (e z)

variable {φ U W} [IsAlgClosure K A] [IsAlgClosure L B]

/-- Pointed reconstruction in the residue dimension gives a
unique lift satisfying the desired action at a matched pair. -/
theorem residue_pointed_unique (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    (hD : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hI : ∀ g : Gal(A/K), g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    (h : Pointed R₁ R₂ (ResidueField U) (ResidueField W)) :
    ∃! e : ResidueField W ≃+* ResidueField U, RealizesResidue φ U W e := by
  obtain ⟨ψ, hψ⟩ := residue_groups p hD hI
  obtain ⟨e, ⟨hb, he⟩, hu⟩ := h ψ
  refine ⟨e, ⟨hb, fun s t ht z ↦ ?_⟩, fun f hf ↦ hu f ⟨hf.1, fun g z ↦ ?_⟩⟩
  · rw [← hψ s t ht, he, e.apply_symm_apply]
  obtain ⟨s, rfl⟩ := absolute_residue_surjective K A U p g
  let t : W.decompositionSubgroup L := ⟨φ s.val, (hD _).mp s.property⟩
  rw [hψ s t rfl, ← hf.2 s t rfl z, f.symm_apply_apply]

end Nyll.NeukirchUchida.Positive
