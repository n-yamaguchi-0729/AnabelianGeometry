/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.Coarsening
public import Nyll.NeukirchUchida.Positive.Rank.FullEquivalence
public import Nyll.NeukirchUchida.Positive.Rank.FullFrobenius

/-! # Transporting rank-one coarsenings by inertia witnesses -/

public section

namespace Nyll.NeukirchUchida.Positive

open scoped Pointwise
open Nyll.NeukirchUchida.Cyclotomic

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] {U S : ValuationSubring A} {W T : ValuationSubring B}
    {p ℓ : ℕ} [Fact p.Prime]

include p in
/-- Inertia fixes each prime-power tower of roots of unity away
from the residue characteristic. -/
theorem fixes_tower_of_inertia [CharP B p] [hℓ : Fact ℓ.Prime] {τ : Gal(B/L)}
    (h : τ ∈ T.inertiaSubgroupIn L) (n : ℕ) : Fixes τ (ℓ ^ n) := by
  obtain ⟨t, ht, rfl⟩ := (T.mem_inertiaSubgroupIn_iff L).mp h
  intro z hz
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩
  have hv : T.valuation z = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (pow_ne_zero n hℓ.out.ne_zero)).mp
    rw [← map_pow, hz, map_one]
  exact inertia_fixed_unit (p := p) (ℓ := ℓ ^ n) hv t ht (by rw [hz, map_one])

private theorem decomposition_of_refinement (hw : IsCoatom W) (ht : T ≤ W) {r : Gal(B/L)}
    (h : r ∈ T.inertiaSubgroupIn L) : r ∈ W.decompositionSubgroup L := by
  obtain ⟨s, _, rfl⟩ := (T.mem_inertiaSubgroupIn_iff L).mp h
  exact Rigid.decomposition_le hw ht s.property

variable [IsAlgClosure K A] [IsAlgClosure L B] {d : ℕ}
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include p in
/-- If the image of a coarsening's inertia belongs to the inertia
of a full-rank refinement, its whole decomposition group stabilizes
the unique rank-one coarsening on the target side. -/
theorem decomposition_of_coarse_inertia [CharP K p] [CharP L p]
    (hr : ValueRankAtLeast K d S) (hd : Algebra.trdeg k K = d)
    (hs : S ≤ U) (hu : U ≠ ⊤) (ht : T ≤ W) (hw : IsCoatom W)
    (hI : ∀ g ∈ U.inertiaSubgroupIn K, φ g ∈ T.inertiaSubgroupIn L)
    (g : Gal(A/K)) (hg : g ∈ U.decompositionSubgroup K) : φ g ∈ W.decompositionSubgroup L := by
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hne : ℓ ≠ p := by omega
  obtain ⟨x, hx⟩ := hr
  obtain ⟨s, hi, hp, hn⟩ := coarsening_witness k hs hne hu hx hd
  have hr' := hI _ ((U.mem_inertiaSubgroupIn_iff K).mpr ⟨s, hi, rfl⟩)
  have hn' : φ s.val ≠ 1 := (map_ne_one_iff φ φ.injective).mpr hn
  change φ g • W = W
  refine unique_of_tower hne (hp.map φ) hn' (fixes_tower_of_inertia (p := p) hr')
    (Rigid.smul_coatom _ hw) hw ?_ (decomposition_of_refinement hw ht hr')
  have hnorm : (U.inertiaSubgroup K).Normal := by
    unfold ValuationSubring.inertiaSubgroup
    infer_instance
  let a : U.decompositionSubgroup K := ⟨g, hg⟩
  have hconj : g⁻¹ * s.val * g ∈ U.inertiaSubgroupIn K := by
    have h := hnorm.conj_mem s hi a⁻¹
    rw [inv_inv] at h
    exact (U.mem_inertiaSubgroupIn_iff K).mpr ⟨_, h, rfl⟩
  have h := decomposition_of_refinement hw ht (hI _ hconj)
  rw [map_mul, map_mul, map_inv] at h
  unfold ValuationSubring.decompositionSubgroup
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply]
  exact h

variable [Infinite K] [Infinite L]

include l in
/-- Rank-one coarsenings of corresponding full-rank valuations
have exactly matching decomposition subgroups. -/
theorem coarse_pair (hd : Algebra.trdeg k K = d)
    (hr : ValueRankAtLeast K d S) (hr' : ValueRankAtLeast L d T)
    (hs : S ≤ U) (hu : IsCoatom U) (ht : T ≤ W) (hw : IsCoatom W)
    (hI : ∀ g : Gal(A/K), g ∈ S.inertiaSubgroupIn K ↔ φ g ∈ T.inertiaSubgroupIn L)
    (g : Gal(A/K)) : g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  refine ⟨decomposition_of_coarse_inertia (p := p) k φ hr hd hs hu.1 ht hw
    (fun s h ↦ (hI s).mp (inertia_refinement hs h)) g, fun hg ↦ ?_⟩
  have hI' (t : Gal(B/L)) (h : t ∈ W.inertiaSubgroupIn L) :
      φ.symm t ∈ S.inertiaSubgroupIn K := by
    rw [hI, φ.apply_symm_apply]
    exact inertia_refinement ht h
  simpa only [φ.symm_apply_apply] using decomposition_of_coarse_inertia (p := p) l φ.symm hr'
    (trdeg_nat_of_iso k l φ hd) ht hw.1 hs hu hI' _ hg

include l in
/-- Matching decomposition groups of rank-one coarsenings preserves
every full-rank refinement, including those whose ordered value
group is not lexicographic. -/
theorem refinement_of_coarse_decomposition (hd : Algebra.trdeg k K = d)
    (hr : ValueRankAtLeast K d S) (hs : S ≤ U) (hu : IsCoatom U) (hw : IsCoatom W)
    (hI : ∀ g ∈ S.inertiaSubgroupIn K, φ g ∈ T.inertiaSubgroupIn L)
    (hD : ∀ g ∈ U.decompositionSubgroup K, φ g ∈ W.decompositionSubgroup L) : T ≤ W := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  have : CharP B p := charP_of_injective_ringHom (algebraMap L B).injective p
  obtain ⟨ℓ, hle, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hne : ℓ ≠ p := by omega
  obtain ⟨x, hx⟩ := hr
  obtain ⟨s, hi, hs', hn⟩ := coarsening_witness k hs hne hu.1 hx hd
  have ht := hI _ (inertia_refinement hs ((U.mem_inertiaSubgroupIn_iff K).mpr ⟨s, hi, rfl⟩))
  have hn' : φ s.val ≠ 1 := (map_ne_one_iff φ φ.injective).mpr hn
  obtain ⟨t, ht', he⟩ := (T.mem_inertiaSubgroupIn_iff L).mp ht
  obtain ⟨V, hv, htv⟩ := rank_one_coarsening (K := L) l
    (proper_of_inertia ht' (he.symm ▸ hn'))
  have he' := unique_of_tower hne (hs'.map φ) hn' (fixes_tower_of_inertia (p := p) ht)
    hv hw (decomposition_of_refinement hv htv ht) (hD _ s.property)
  exact he' ▸ htv

include l in
/-- The decomposition group of a rank-one coarsening of a
full-rank valuation identifies a unique rank-one target. -/
theorem existsUnique_coarse_decomposition (hd : Algebra.trdeg k K = d)
    (hr : ValueRankAtLeast K d S) (hs : S ≤ U) (hu : IsCoatom U) :
    ∃! W : ValuationSubring B, IsCoatom W ∧
      ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L := by
  obtain ⟨T, ht, _, hI⟩ := full_correspondence k l φ hd hr
  have hn : T ≠ ⊤ := by
    obtain ⟨y, hy⟩ := ht
    have := finite_residue_of_full_values l hy (trdeg_nat_of_iso k l φ hd).le
    exact proper_of_finite_residue (K := L)
  obtain ⟨W, hw, htw⟩ := rank_one_coarsening (K := L) l hn
  refine ⟨W, ⟨hw, coarse_pair k l φ hd hr ht hs hu htw hw hI⟩, ?_⟩
  rintro V ⟨hv, hV⟩
  exact Rigid.coarsening_unique hv hw (refinement_of_coarse_decomposition k l φ hd hr hs hu hv
    (fun g ↦ (hI g).mp) (fun g ↦ (hV g).mp)) htw

end Nyll.NeukirchUchida.Positive
