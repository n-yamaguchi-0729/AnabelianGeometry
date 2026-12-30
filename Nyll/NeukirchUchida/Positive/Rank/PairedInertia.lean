/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.InertiaRigid
public import Nyll.NeukirchUchida.Positive.Rank.InertiaImage
public import Nyll.NeukirchUchida.Positive.Rank.DecompositionLimit

/-! # Matching the full inertia groups after adjoining roots of unity -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open Horizontal (ValueIndependent ValueBasis)

universe u v

section Inclusion

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {U : ValuationSubring A} {W : ValuationSubring B}
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
    (k : Type*) [Field k] [Finite k] [Algebra k K] [Algebra.EssFiniteType k K]
    {d : ℕ} {x : Fin d → Kˣ} [Finite (ResidueField (W.comap (algebraMap L B)))]

include p in
/-- Inertia inclusion in the ambient automorphism group follows
from the decomposition inclusion for full-rank source valuations. -/
theorem full_inertia_inclusion (φ : Gal(A/K) ≃ₜ* Gal(B/L))
    (hx : ValueIndependent (U.comap (algebraMap K A)) x) (hd : Algebra.trdeg k K = d)
    (hD : ∀ g : U.decompositionSubgroup K, φ g.val ∈ W.decompositionSubgroup L)
    {g : Gal(A/K)} (hg : g ∈ U.inertiaSubgroupIn K) : φ g ∈ W.inertiaSubgroupIn L := by
  obtain ⟨s, hs, rfl⟩ := (U.mem_inertiaSubgroupIn_iff K).mp hg
  by_cases h : s.val = 1
  · rw [h, map_one]
    exact Subgroup.one_mem _
  exact (W.mem_inertiaSubgroupIn_iff L).mpr ⟨_,
    full_inertia_image (p := p) k φ (proper_of_inertia hs h) hx hd hD s hs, rfl⟩

end Inclusion

variable {K A : Type u} {L B : Type v} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    {U : ValuationSubring A} {p ℓ : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]
    [hℓ : Fact ℓ.Prime] {ζ : K} {ξ : L}
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    {d : ℕ} {x : Fin d → Kˣ}

include l in
/-- After adjoining a primitive root of an auxiliary odd prime,
decomposition inclusions in opposite directions give matching
inertia. Rigidity identifies the twice-transported valuation. -/
theorem paired_above_roots (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ho : Odd ℓ)
    (hne : ℓ ≠ p) (hζ : IsPrimitiveRoot ζ ℓ) (hξ : IsPrimitiveRoot ξ ℓ)
    (hx : ValueIndependent (U.comap (algebraMap K A)) x) (hd : Algebra.trdeg k K = d) :
    ∃ W : ValuationSubring B, (∃ y : Fin d → Lˣ, ValueIndependent (W.comap (algebraMap L B)) y) ∧
      ∀ g : Gal(A/K), g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L := by
  obtain ⟨W, hW, _, hw, ⟨b⟩⟩ :=
    stable_full_valuation (U := U) k l φ ho hne hne hζ hξ hx hd
  obtain ⟨y, hy⟩ := basis_values b
  have hi := (hy ℓ).independent hℓ.out.one_lt
  have he : Algebra.trdeg l L = d := by
    have ht := trdeg_eq_of_iso k l φ
    rw [hd, Cardinal.lift_natCast] at ht
    exact Cardinal.lift_inj.mp (ht.symm.trans (Cardinal.lift_natCast d).symm)
  obtain ⟨V, hV, _, hv, _⟩ :=
    stable_full_valuation (U := W) l k φ.symm ho hne hne hξ hζ hi he
  have hf {g : Gal(A/K)} (hg : g ∈ U.inertiaSubgroupIn K) :=
    full_inertia_inclusion (p := p) k φ hx hd hW hg
  have hu : U = V := by
    apply eq_of_full_inertia_le (p := p) k hx hd
    intro g hg
    simpa only [φ.symm_apply_apply] using
      full_inertia_inclusion (p := p) l φ.symm hi he hV (hf hg)
  subst V
  refine ⟨W, ⟨y, hi⟩, fun g ↦ ⟨hf, fun hg ↦ ?_⟩⟩
  simpa only [φ.symm_apply_apply] using full_inertia_inclusion (p := p) l φ.symm hi he hV hg

end Nyll.NeukirchUchida.Positive
