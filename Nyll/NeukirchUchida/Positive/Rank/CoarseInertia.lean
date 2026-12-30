/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.IntegralRefinements
public import Nyll.NeukirchUchida.Positive.Rank.CoarsePair

/-! # Full inertia of rank-one coarsenings -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Infinite K] [Infinite L] {d : ℕ}
    {U S : ValuationSubring A} {W T : ValuationSubring B}
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

include k in
/-- Each full-rank refinement on the target side transports back
to a refinement of the source. Their inertia intersection captures
even the wild part of inertia. -/
theorem coarse_inertia_image (he : Algebra.trdeg l L = d)
    (ht : ValueRankAtLeast L d T) (htw : T ≤ W) (hu : IsCoatom U) (hw : IsCoatom W)
    (hD : ∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L)
    {g : Gal(A/K)} (hg : g ∈ U.inertiaSubgroupIn K) : φ g ∈ W.inertiaSubgroupIn L := by
  apply (inertia_iff_refinements l ht he htw _).mpr
  intro P hp hr
  obtain ⟨Q, _, _, hI⟩ := full_correspondence l k φ.symm he hr
  have hQ := refinement_of_coarse_decomposition l k φ.symm he hr hp hw hu
    (fun s ↦ (hI s).mp) (fun s hs ↦ by rwa [hD, φ.apply_symm_apply])
  apply (hI (φ g)).mpr
  rw [φ.symm_apply_apply]
  exact inertia_refinement hQ hg

include l in
/-- Coarsenings of full-rank valuations correspond in arbitrary
dimension. The output identifies decomposition, full inertia and
a matching refinement simultaneously. -/
theorem coarse_correspondence (hd : Algebra.trdeg k K = d)
    (hr : ValueRankAtLeast K d S) (hs : S ≤ U) (hu : IsCoatom U) :
    ∃ W : ValuationSubring B, IsCoatom W ∧
      (fullRankEquiv k l φ hd ⟨S, hr⟩).val ≤ W ∧
      (∀ g : Gal(A/K), g ∈ U.decompositionSubgroup K ↔ φ g ∈ W.decompositionSubgroup L) ∧
      ∀ g : Gal(A/K), g ∈ U.inertiaSubgroupIn K ↔ φ g ∈ W.inertiaSubgroupIn L := by
  obtain ⟨W, ⟨hw, hD⟩, _⟩ := existsUnique_coarse_decomposition k l φ hd hr hs hu
  let v := fullRankEquiv k l φ hd ⟨S, hr⟩
  have ht : v.val ≤ W := refinement_of_coarse_decomposition k l φ hd hr hs hu hw
    (fun g ↦ (fullRankEquiv_inertia k l φ hd ⟨S, hr⟩ g).mp) (fun g ↦ (hD g).mp)
  have he := trdeg_nat_of_iso k l φ hd
  refine ⟨W, hw, ht, hD, fun g ↦ ⟨coarse_inertia_image k l φ he v.property ht hu hw hD,
    fun hg ↦ ?_⟩⟩
  have hD' (s : Gal(B/L)) :
      s ∈ W.decompositionSubgroup L ↔ φ.symm s ∈ U.decompositionSubgroup K := by
    rw [hD, φ.apply_symm_apply]
  simpa only [φ.symm_apply_apply] using coarse_inertia_image l k φ.symm hd hr hs hw hu hD' hg

end Nyll.NeukirchUchida.Positive
