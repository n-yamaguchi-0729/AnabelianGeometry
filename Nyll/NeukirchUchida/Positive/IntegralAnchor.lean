/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.AperiodicResidue
public import Nyll.ValuedFieldTheory.Valuation.Subring.IntersectionOverring

/-! # Recovering all valuations from pole sets on nonconstant reductions -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {A B : Type*} [Field A] [Field B] {V : ValuationSubring B}
    {p : ℕ} [Fact p.Prime] [CharP B p]

/-- On the elements with nonconstant reduction at a single auxiliary
place, even the pole sets alone determine every valuation ring.
No residue comparison away from the auxiliary place is needed. -/
theorem integral_of_aperiodic_support (hv : ∃ x, AperiodicResidue p V x)
    (hV₀ : IsCoatom V) (U : ValuationSubring A) (W : ValuationSubring B)
    (hn : W ≠ ⊤) (i : B →+* A)
    (h : ∀ b : B, AperiodicResidue p V b → (b ∈ W ↔ i b ∈ U)) :
    W ≤ U.comap i := by
  obtain ⟨x, hx, hx'⟩ := exists_aperiodic_integral hv W
  have h₀ (b : B) (hb : b ∈ V) (hc : b ∈ W) : b ∈ U.comap i := by
    by_cases hn : AperiodicResidue p V b
    · exact (h b hn).mp hc
    have hy := (h _ (hx.add_of_not hb hn)).mp (W.add_mem _ _ hx' hc)
    have hs := U.sub_mem hy ((h x hx).mp hx')
    rw [map_add, add_sub_cancel_left] at hs
    exact hs
  rcases ValuationSubring.le_or_le_of_inter V W (U.comap i) h₀ with hV | hW
  · have hle : V ≤ W := by
      intro b hb
      by_cases hn : AperiodicResidue p V b
      · exact (h b hn).mpr (hV hb)
      have hy := (h _ (hx.add_of_not hb hn)).mpr (hV (V.add_mem _ _ hx.choose hb))
      have hs := W.sub_mem hy hx'
      rwa [add_sub_cancel_left] at hs
    exact (hle.eq_of_not_lt (fun hs ↦ hn (hV₀.2 _ hs))) ▸ hV
  exact hW

end Nyll.NeukirchUchida.Positive
