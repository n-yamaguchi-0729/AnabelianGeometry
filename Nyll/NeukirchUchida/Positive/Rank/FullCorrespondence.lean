/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.PairedDescent
public import Nyll.NeukirchUchida.Positive.Characteristic

/-! # Full-rank valuations are intrinsic to the absolute Galois group -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) {d : ℕ}

include l φ in
/-- A natural-number transcendence degree is shared by both fields. -/
theorem trdeg_nat_of_iso (hd : Algebra.trdeg k K = d) : Algebra.trdeg l L = d := by
  have ht := trdeg_eq_of_iso k l φ
  rw [hd, Cardinal.lift_natCast] at ht
  exact Cardinal.lift_inj.mp (ht.symm.trans (Cardinal.lift_natCast d).symm)

variable [Infinite K] [Infinite L] {U : ValuationSubring A} {W : ValuationSubring B}

include k l φ in
/-- A common prime for two infinite finitely generated fields with
isomorphic absolute groups in positive characteristic. -/
theorem common_prime_of_iso : ∃ p : ℕ, Fact p.Prime ∧ CharP K p ∧ CharP L p := by
  obtain h | ⟨p, hp, hc⟩ := CharP.exists' k
  · have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
    exact False.elim (not_finite k)
  have hK : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have he := ringChar_eq_of_iso (k := k) (l := l) φ
  exact ⟨p, hp, hK, (ringChar.eq_iff (R := L)).mp (he.symm.trans (ringChar.eq K p))⟩

include l in
/-- Among full-rank valuations, a decomposition inclusion gives
an inertia inclusion without any auxiliary hypotheses. -/
theorem inertia_of_full_decomposition (hd : Algebra.trdeg k K = d)
    (hu : ValueRankAtLeast K d U) (hw : ValueRankAtLeast L d W)
    (h : ∀ g ∈ U.decompositionSubgroup K, φ g ∈ W.decompositionSubgroup L)
    {s : Gal(A/K)} (hs : s ∈ U.inertiaSubgroupIn K) : φ s ∈ W.inertiaSubgroupIn L := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hw
  have : Finite (ResidueField (W.comap (algebraMap L B))) :=
    finite_residue_of_full_values l hy (trdeg_nat_of_iso k l φ hd).le
  exact full_inertia_inclusion (p := p) k φ hx hd (fun g ↦ h g.val g.property) hs

include l in
/-- A full-rank valuation has a matching full-rank valuation. Its
decomposition group and its entire inertia group correspond. -/
theorem full_correspondence (hd : Algebra.trdeg k K = d) (hu : ValueRankAtLeast K d U) :
    ∃ W : ValuationSubring B, ValueRankAtLeast L d W ∧
      (∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L) ∧
      ∀ g : Gal(A/K), g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  obtain ⟨W, hw, h⟩ := full_decomposition_pair (p := p) k l φ hu hd
  refine ⟨W, hw, h, fun g ↦ ⟨inertia_of_full_decomposition k l φ hd hu hw
    (fun s ↦ (h s).mp), fun hg ↦ ?_⟩⟩
  have he := trdeg_nat_of_iso k l φ hd
  have h' (s : Gal(B/L)) (hs : s ∈ W.decompositionSubgroup L) :
      φ.symm s ∈ U.decompositionSubgroup K := by
    rwa [h, φ.apply_symm_apply]
  simpa only [φ.symm_apply_apply] using inertia_of_full_decomposition l k φ.symm he hw hu h' hg

include l in
/-- The target is characterized by inertia inclusion alone. The
uniqueness assertion ranges over all valuations of the closure. -/
theorem existsUnique_full_inertia (hd : Algebra.trdeg k K = d) (hu : ValueRankAtLeast K d U) :
    ∃! W : ValuationSubring B, ∀ g ∈ U.inertiaSubgroupIn K, φ g ∈ W.inertiaSubgroupIn L := by
  obtain ⟨p, hp, hK, hL⟩ := common_prime_of_iso k l φ
  obtain ⟨W, ⟨y, hy⟩, _, h⟩ := full_correspondence k l φ hd hu
  refine ⟨W, fun g ↦ (h g).mp, fun V hv ↦ Eq.symm ?_⟩
  apply eq_of_full_inertia_le (p := p) l hy (trdeg_nat_of_iso k l φ hd)
  intro s hs
  obtain ⟨g, rfl⟩ := φ.surjective s
  exact hv g ((h g).mpr hs)

end Nyll.NeukirchUchida.Positive
