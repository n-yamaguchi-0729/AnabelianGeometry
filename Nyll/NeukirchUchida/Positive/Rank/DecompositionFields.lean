/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.ClosedSubgroups
public import Nyll.NeukirchUchida.Positive.Rank.DivisorRecognition
public import Nyll.ValuedFieldTheory.Ramification.ClosedSubgroups

/-! # Realization from separable decomposition fields at divisors -/

public section

universe u

open IntermediateField Nyll.NeukirchUchida.Cyclotomic

namespace Nyll.NeukirchUchida.Positive

variable {K : Type u} {L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure L B]

/-- An automorphism stabilizes the pullback of a valuation if it fixes
the images of the separable elements of the decomposition field. No
comparison between the two ground fields is required. -/
theorem pullback_decomposition_of_fixed (e : B ≃+* A) (W : ValuationSubring B)
    (g : Gal(A/K)) (h : ∀ b ∈ separableClosure L B,
      b ∈ fixedField (W.decompositionSubgroup L) → g (e b) = e b) :
    g ∈ (W.comap e.symm.toRingHom).decompositionSubgroup K := by
  have hb (c : L) : g (e (algebraMap L B c)) = e (algebraMap L B c) :=
    h _ ((separableClosure L B).algebraMap_mem c)
      ((fixedField (W.decompositionSubgroup L)).algebraMap_mem c)
  let t : Gal(B/L) := AlgEquiv.ofCommutes (e.trans (g.toRingEquiv.trans e.symm))
    fun c ↦ e.symm_apply_eq.mpr (hb c)
  have ht : t ∈ W.decompositionSubgroup L := by
    apply (mem_closed_iff_fixes_separable
      (RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup_isClosed L W)
      t).mpr
    exact fun b hs hf ↦ e.symm_apply_eq.mpr (h b hs hf)
  apply (pullback_decomposition e.symm W t g ?_).mp ht
  intro a
  change g a = e (e.symm (g (e (e.symm a))))
  rw [e.apply_symm_apply, e.apply_symm_apply]

variable [IsAlgClosure K A] [Infinite K] [Infinite L]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (e : B ≃+* A)

local notation "Divs" =>
  {U : ValuationSubring A // IsDivisorial k (U.comap (algebraMap K A))}

/-- It suffices to choose one nontrivial primary inertia element at each
prolongation of a divisor. Its only test is to fix the image of the
separable decomposition field on the other side. A single auxiliary
prime away from the characteristic works simultaneously at every place. -/
theorem realization_iff_decomposition_fields {ℓ p : ℕ} [Fact p.Prime] [CharP K p]
    [Fact ℓ.Prime] (hne : ℓ ≠ p) :
    (∀ (g : Gal(A/K)) (b : B), φ g b = e.symm (g (e b))) ↔
      ∀ u : Divs, ∃ g ∈ u.val.inertiaSubgroupIn K, IsPElement ℓ g ∧ g ≠ 1 ∧
        ∀ b ∈ separableClosure L B,
          b ∈ fixedField ((divisorialEquiv k l φ u).val.decompositionSubgroup L) →
            g (e b) = e b := by
  constructor
  · intro h u
    obtain ⟨d, hd⟩ := u.property.dimension
    obtain ⟨S, hs, x, hx⟩ := u.property.refinement hd
    obtain ⟨s, hi, hp, hn⟩ := coarsening_witness k hs hne u.property.coatom.1 hx hd
    refine ⟨s.val, (u.val.mem_inertiaSubgroupIn_iff K).mpr ⟨s, hi, rfl⟩, hp, hn,
      fun b _ hb ↦ ?_⟩
    have he := (mem_fixedField_iff _ _).mp hb (φ s.val)
      ((divisorialEquiv_decomposition k l φ u s.val).mp s.property)
    exact e.symm_apply_eq.mp ((h s.val b).symm.trans he)
  intro h
  apply (realization_iff_divisors k l φ e).mpr
  intro u
  obtain ⟨g, hi, hp, hn, hg⟩ := h u
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  let w := divisorialEquiv k l φ u
  have hd : g ∈ u.val.decompositionSubgroup K := by
    obtain ⟨t, _, rfl⟩ := (u.val.mem_inertiaSubgroupIn_iff K).mp hi
    exact t.property
  have he := unique_of_tower hne hp hn (fixes_tower_of_inertia (p := p) hi)
    (((pullbackOrder e.symm).isCoatom_iff _).mpr w.property.coatom) u.property.coatom
    (pullback_decomposition_of_fixed e w.val g hg) hd
  exact (pullbackOrder e).symm_apply_eq.mp he

end Nyll.NeukirchUchida.Positive
