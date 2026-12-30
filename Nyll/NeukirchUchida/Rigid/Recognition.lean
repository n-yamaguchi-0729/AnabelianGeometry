/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.Full
public import Nyll.NeukirchUchida.Detection.OpenGroup

/-!
# Detecting subgroups of valuation decomposition groups

A closed subgroup passing the pair test lies in a decomposition group of a
nontrivial valuation. Requiring both generators to be squares in the ambient
group makes the full criterion intrinsic to the group.
-/

public section

namespace Nyll.NeukirchUchida.Rigid

open Detection IntermediateField Nyll.NeukirchUchida.Cyclotomic

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [CharZero K] [IsAlgClosure K A]
    {H : Subgroup Gal(A/K)} {σ τ : H}

/-- Recognition for a closed subgroup with a generating pair fixing the fourth roots. -/
theorem Pair.containment (h : Pair σ τ) (hc : IsClosed (H : Set Gal(A/K)))
    (hs : Fixes σ.val 4) (ht : Fixes τ.val 4) :
    ∃ U : ValuationSubring A, U.comap (algebraMap K A) ≠ ⊤ ∧ H ≤ U.decompositionSubgroup K := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  let F := fixedField H
  have : IsAlgClosure F A :=
    ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) F⟩
  let e := (closedGroupEquiv H hc).symm
  have fix (g : H) (hg : Fixes g.val 4) (z : A) (hz : z ^ 2 = -1) : e g z = z :=
    hg z (by rw [show 4 = 2 * 2 from rfl, pow_mul, hz, neg_sq, one_pow])
  obtain ⟨U, hu, he⟩ := (h.map e).decomposition (fix σ hs) (fix τ ht)
  refine ⟨U, fun ht ↦ hu (U.eq_top_of_comap_eq_top ht), ?_⟩
  intro g hg
  change e ⟨g, hg⟩ ∈ U.decompositionSubgroup F
  rw [he]
  exact Subgroup.mem_top _

/-- An entirely group-theoretic sufficient condition for containment in a nontrivial
decomposition group, with no arithmetic hypotheses other than characteristic zero. -/
theorem Pair.containment_of_squares (h : Pair σ τ) (hc : IsClosed (H : Set Gal(A/K)))
    (hs : ∃ s : Gal(A/K), σ.val = s ^ 2) (ht : ∃ t : Gal(A/K), τ.val = t ^ 2) :
    ∃ U : ValuationSubring A, U.comap (algebraMap K A) ≠ ⊤ ∧ H ≤ U.decompositionSubgroup K := by
  obtain ⟨s, hσ⟩ := hs
  obtain ⟨t, hτ⟩ := ht
  exact h.containment hc (hσ.symm ▸ fixes_sq s) (hτ.symm ▸ fixes_sq t)

end Nyll.NeukirchUchida.Rigid
