/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorEquivalence

/-! # Compatibility of reconstructed valuations in towers -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {K L D C A B : Type*} [Field K] [Field L] [Field D] [Field C] [Field A] [Field B]
    [Algebra K D] [Algebra L C] [Algebra K A] [Algebra L B] [Algebra D A] [Algebra C B]
    [IsScalarTower K D A] [IsScalarTower L C B] [IsAlgClosure K A] [IsAlgClosure L B]
    [IsAlgClosure D A] [IsAlgClosure C B] [Infinite K] [Infinite L] [Infinite D] [Infinite C]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l] [Algebra k K] [Algebra l L]
    [Algebra k D] [Algebra l C] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType l L]
    [Algebra.EssFiniteType k D] [Algebra.EssFiniteType l C]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (ψ : Gal(A/D) ≃ₜ* Gal(B/C)) {d : ℕ}
    (hψ : ∀ g, (ψ g).restrictScalars L = φ (g.restrictScalars K))

local notation "Flags" F:max E:max => {U : ValuationSubring E // ValueRankAtLeast F d U}
local notation "Divs" r:max F:max E:max =>
  {U : ValuationSubring E // IsDivisorial r (U.comap (algebraMap F E))}

include hψ in
/-- The matching on prolonged full-rank valuations is unchanged
after restricting to a pair of corresponding open subgroups. -/
theorem fullRankEquiv_tower (hd : Algebra.trdeg k K = d) (he : Algebra.trdeg k D = d)
    (u : Flags K A) (v : Flags D A) (hv : v.val = u.val) :
    (fullRankEquiv k l ψ he v).val = (fullRankEquiv k l φ hd u).val := by
  refine (existsUnique_full_inertia k l ψ he v.property).unique
    (fun g ↦ (fullRankEquiv_inertia k l ψ he v g).mp) ?_
  intro g hg
  rw [hv] at hg
  have h : g.restrictScalars K ∈ u.val.inertiaSubgroupIn K :=
    mem_inertia_iff_difference.mpr ((mem_inertia_iff_difference (g := g)).mp hg)
  have ht := (fullRankEquiv_inertia k l φ hd u _).mp h
  rw [← hψ] at ht
  exact mem_inertia_iff_difference.mpr
    ((mem_inertia_iff_difference (g := (ψ g).restrictScalars L)).mp ht)

include hψ in
/-- The same compatibility for divisors uses only the decomposition
subgroup, without choosing a full refinement at the new level. -/
theorem divisorialEquiv_tower (u : Divs k K A) (v : Divs k D A) (hv : v.val = u.val) :
    (divisorialEquiv k l ψ v).val = (divisorialEquiv k l φ u).val := by
  refine (unique_divisor_image k l ψ v.property).unique
    ⟨(divisorialEquiv k l ψ v).property.coatom, divisorialEquiv_decomposition k l ψ v⟩
    ⟨(divisorialEquiv k l φ u).property.coatom, fun g ↦ ?_⟩
  rw [hv]
  change g.restrictScalars K ∈ u.val.decompositionSubgroup K ↔
    (ψ g).restrictScalars L ∈ (divisorialEquiv k l φ u).val.decompositionSubgroup L
  rw [hψ, divisorialEquiv_decomposition k l φ u]

end Nyll.NeukirchUchida.Positive
