/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.ResidualValues
public import Nyll.NeukirchUchida.Positive.Rank.ResiduePointed

/-! # Inertia and composition of valuations on residue fields -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing
open scoped Horizontal

variable {K A : Type*} [Field K] [Field A] [Algebra K A] {S U : ValuationSubring A}

private theorem residual_nonunit (h : S ≤ U) (a : U) :
    (S.residueValuationSubring U h).valuation (residue U a) < 1 ↔ S.valuation a < 1 := by
  by_cases ha : (a : A) ∈ S
  · exact S.residueValuationSubring_valuation_lt_one_iff U h ⟨a, ha⟩
  have hb := mt (residual_membership h a).mpr ha
  exact iff_of_false (fun he ↦ hb (((S.residueValuationSubring U h).valuation_le_one_iff _).mp
    he.le)) (fun he ↦ ha ((S.valuation_le_one_iff _).mp he.le))

/-- In the decomposition group of a coarser valuation, inertia
of the refinement is the inverse image of residue inertia. -/
theorem residual_inertia (h : S ≤ U) (s : U.decompositionSubgroup K) :
    s.val ∈ S.inertiaSubgroupIn K ↔ Horizontal.residueAction K U s ∈
      (S.residueValuationSubring U h).inertiaSubgroupIn
        (ResidueField (U.comap (algebraMap K A))) := by
  rw [mem_inertia_iff_difference, mem_inertia_iff_difference]
  constructor
  · intro hs z hz
    obtain ⟨a, rfl⟩ := residue_surjective z
    rw [Horizontal.residueAction_apply, ← map_sub, residual_nonunit]
    exact hs a ((residual_membership h a).mpr hz)
  intro hr x hx
  let a : U := ⟨x, h hx⟩
  have he := hr (residue U a) ((residual_membership h a).mp hx)
  rw [Horizontal.residueAction_apply, ← map_sub, residual_nonunit] at he
  exact he

/-- Every prescribed valuation of the residue is realized by a
refinement with precisely that induced valuation subring. -/
theorem realizes_residual_valuation (U : ValuationSubring A)
    (R : ValuationSubring (ResidueField U)) :
    ∃ (P : ValuationSubring A) (h : P ≤ U), P.residueValuationSubring U h = R := by
  obtain ⟨P, h, he, _⟩ := Horizontal.exists_refinement U R
  refine ⟨P, h, SetLike.ext fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective z
  exact (residual_membership h x).symm.trans (he x)

variable {L B : Type*} [Field L] [Field B] [Algebra L B] {W : ValuationSubring B}
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)} {e : ResidueField W ≃+* ResidueField U}

/-- A pointed residue isomorphism transports the inertia of every
valuation of its residue closure. -/
theorem RealizesResidue.inertia (he : RealizesResidue φ U W e)
    (s : U.decompositionSubgroup K) (t : W.decompositionSubgroup L)
    (ht : t.val = φ s.val) (R : ValuationSubring (ResidueField U))
    (hs : Horizontal.residueAction K U s ∈
      R.inertiaSubgroupIn (ResidueField (U.comap (algebraMap K A)))) :
    Horizontal.residueAction L W t ∈ (R.comap e.toRingHom).inertiaSubgroupIn
      (ResidueField (W.comap (algebraMap L B))) := by
  rw [mem_inertia_iff_difference] at hs ⊢
  intro a ha
  have h := hs (e a) ha
  rw [← he.2 s t ht, ← map_sub] at h
  exact (R.valuation_comap_isEquiv e.toRingHom).lt_one_iff_lt_one.mp h

end Nyll.NeukirchUchida.Positive
