/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.Divisorial
public import Nyll.NeukirchUchida.Positive.Rank.ResidueGroups
public import Nyll.NeukirchUchida.Positive.Rank.CoarseInertia

/-! # Intrinsic recovery of divisorial places in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal
open Horizontal (ValueBasis)

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] {d r : ℕ}
    {U S : ValuationSubring A} {W T : ValuationSubring B}
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

local notation "V₁" => U.comap (algebraMap K A)
local notation "V₂" => W.comap (algebraMap L B)

/-- Matching decomposition and inertia at coarsenings preserves
the rational rank and the complementary residue dimension. -/
theorem coarse_basis_transport (hd : Algebra.trdeg k K = d)
    (hr : ValueRankAtLeast K d S) (hs : S ≤ U) (ht : ValueRankAtLeast L d T) (htw : T ≤ W)
    (hD : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    (hI : ∀ g : Gal(A/K), g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L)
    (b : ValueBasis V₁ r) :
    Nonempty (ValueBasis V₂ r) ∧ ∃ (e : ℕ) (_ : Algebra l (ResidueField V₂)),
      r + e = d ∧ Algebra.EssFiniteType l (ResidueField V₂) ∧
      Algebra.trdeg l (ResidueField V₂) = e := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have := (residue_perfection_galois K U p).1
  have := (residue_perfection_galois L W p).1
  obtain ⟨ψ, _⟩ := residue_groups p hD hI
  obtain ⟨x, hx⟩ := hr
  obtain ⟨c⟩ := full_value_basis k hx hd.le
  have h : S.comap (algebraMap K A) ≤ (V₁) := fun _ ha ↦ hs ha
  obtain ⟨e, i, he, hi, h₁⟩ := coarsening_residue k h c b hd
  obtain ⟨y, hy⟩ := ht
  obtain ⟨s, f, j, hf, hV, hj, h₂⟩ := coarsening_dimensions l htw hy
    (trdeg_nat_of_iso k l φ hd)
  have hef : e = f := Nat.cast_inj.mp ((trdeg_nat_of_iso k l ψ h₁).symm.trans h₂)
  have hsr : s = r := by omega
  subst s
  exact ⟨hV, f, j, hf, hj, h₂⟩

/-- The absolute Galois group detects all divisors in arbitrary
transcendence degree, together with decomposition and inertia. -/
theorem divisorial_correspondence (hu : IsDivisorial k V₁) :
    ∃ W : ValuationSubring B, IsDivisorial l (W.comap (algebraMap L B)) ∧
      (∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L) ∧
      ∀ g : Gal(A/K), g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L := by
  obtain ⟨d, hd⟩ := hu.dimension
  obtain ⟨S, hs, hr⟩ := hu.refinement hd
  obtain ⟨W, hw, htw, hD, hI⟩ := coarse_correspondence k l φ hd hr hs hu.coatom
  obtain ⟨b⟩ := hu.basis hd
  obtain ⟨_, e, j, he, hf, ht⟩ := coarse_basis_transport k l φ hd hr hs
    (fullRankEquiv k l φ hd ⟨S, hr⟩).property htw hD hI b
  refine ⟨W, ⟨mt W.eq_top_of_comap_eq_top hw.1, j, hf, ?_⟩, hD, hI⟩
  rw [ht, trdeg_nat_of_iso k l φ hd, ← he, Nat.add_comm 1, Nat.cast_succ]

include l in
/-- A divisorial source has a unique match among all rank-one
valuations when decomposition groups agree. -/
theorem unique_divisor_image (hu : IsDivisorial k V₁) :
    ∃! W : ValuationSubring B, IsCoatom W ∧
      ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L := by
  obtain ⟨d, hd⟩ := hu.dimension
  obtain ⟨S, hs, hr⟩ := hu.refinement hd
  exact existsUnique_coarse_decomposition k l φ hd hr hs hu.coatom

end Nyll.NeukirchUchida.Positive
