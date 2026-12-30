/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Rigid.RankOne

/-! # Rank one on a nontrivial restriction -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {A B : Type*} [Field A] [Field B] {U : ValuationSubring A}

/-- The restriction of a rank-one valuation along an arbitrary field
embedding has rank one whenever it is nontrivial. -/
theorem coatom_comap (hu : IsCoatom U) (i : B →+* A) (hn : U.comap i ≠ ⊤) :
    IsCoatom (U.comap i) := by
  refine ⟨hn, fun V hv ↦ ?_⟩
  obtain ⟨x, hx, hnot⟩ := Set.not_subset.mp hv.not_ge
  have h0 : x ≠ 0 := fun he ↦ hnot (he.symm ▸ (U.comap i).zero_mem)
  have hm : (i x)⁻¹ ∈ U.nonunits :=
    U.mem_nonunits_iff_or.mpr (Or.inr (by rw [inv_inv]; exact hnot))
  apply top_unique
  intro z _
  obtain ⟨n, hn⟩ := Rigid.exists_pow_mem hu hm
    (inv_ne_zero ((map_ne_zero_iff i i.injective).mpr h0))
    (i z)
  have hz : z * x⁻¹ ^ n ∈ U.comap i := by
    rw [ValuationSubring.mem_comap, map_mul, map_pow, map_inv₀]
    exact hn
  have ht := V.mul_mem _ _ (hv.le hz) (pow_mem hx n)
  rwa [mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, mul_one] at ht

/-- One implication of a common integrality test determines the
whole preimage valuation when the target has rank one. -/
theorem comap_eq_of_integral (hu : IsCoatom U) (i : B →+* A) {V : ValuationSubring B}
    (hn : V ≠ ⊤) (h : ∀ b, i b ∈ U → b ∈ V) : U.comap i = V := by
  have hle : U.comap i ≤ V := h
  have hv := coatom_comap hu i (fun he ↦ hn (top_unique (he ▸ hle)))
  exact hle.eq_of_not_lt (fun ht ↦ hn (hv.2 _ ht))

end Nyll.NeukirchUchida.Positive
