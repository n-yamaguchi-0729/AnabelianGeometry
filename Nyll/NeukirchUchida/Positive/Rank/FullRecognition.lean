/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorRecognition
public import Nyll.NeukirchUchida.Positive.Rank.DivisorTower

/-! # One-sided tests of integrality on full-rank valuations -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)

variable {d : ℕ} (hd : Algebra.trdeg k K = d)

local notation "Flags" => {S : ValuationSubring A // ValueRankAtLeast K d S}

/-- Every realization transports the entire correspondence on
full-rank valuations. No restriction to discrete valuations is needed. -/
theorem fullRankEquiv_eq_comap
    (he : ∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) (s : Flags) :
    (fullRankEquiv k l φ hd s).val = s.val.comap e.toRingHom := by
  refine (existsUnique_full_inertia k l φ hd s.property).unique
    (fun g ↦ (fullRankEquiv_inertia k l φ hd s g).mp) ?_
  intro g hg
  apply mem_inertia_iff_difference.mpr
  intro b hb
  have hs := mem_inertia_iff_difference.mp hg (e b) hb
  rw [← e.eq_symm_apply.mp (he g b), ← map_sub] at hs
  exact (s.val.valuation_comap_isEquiv e.toRingHom).lt_one_iff_lt_one.mp hs

/-- One implication about integrality at full-rank valuations suffices
for realization. It is enough to compare functions on a refinement of
each divisor and then use faithfulness of the action on the divisors. -/
theorem realization_iff_integral :
    (∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ (s : Flags) (b : B), b ∈ (fullRankEquiv k l φ hd s).val → e b ∈ s.val := by
  constructor
  · intro h s b
    rw [fullRankEquiv_eq_comap k l φ e hd h]
    exact fun hb ↦ hb
  intro h
  apply (realization_iff_divisors k l φ e).mpr
  intro u
  obtain ⟨S, hs, hr⟩ := ((divisorial_iff_rank k hd).mp u.property).2.1
  let s : Flags := ⟨S, hr⟩
  exact Rigid.coarsening_unique (divisorialEquiv k l φ u).property.coatom
    (((pullbackOrder e).isCoatom_iff _).mpr u.property.coatom)
    ((divisorialEquiv_refinement k l φ hd s u).mp hs)
    (fun _ hb ↦ hs (h s _ hb))

end Nyll.NeukirchUchida.Positive
