/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.DivisorAction

/-! # Comparing values of conjugate embeddings -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {K L D A B : Type*} [Field K] [Field L] [Field D] [Field A] [Field B]
    (U : ValuationSubring A) (W : ValuationSubring B) (i : D →+* A) (j : D →+* B)

private theorem preserves_le (h : ∀ x, j x ∈ W → i x ∈ U)
    {x y : D} (he : W.valuation (j x) ≤ W.valuation (j y)) :
    U.valuation (i x) ≤ U.valuation (i y) := by
  obtain ⟨c, hc⟩ := ((W.comap j).valuation_le_iff x y).mp
    ((W.valuation_comap_isEquiv j x y).mp he)
  refine (U.valuation_le_iff _ _).mpr ⟨⟨i c, h c c.property⟩, ?_⟩
  change i (c : D) * i y = i x
  rw [← map_mul, hc]

/-- An integral embedding preserves equality of valuations. -/
theorem preserves_value_eq (h : ∀ x, j x ∈ W → i x ∈ U)
    {x y : D} (he : W.valuation (j x) = W.valuation (j y)) :
    U.valuation (i x) = U.valuation (i y) :=
  (preserves_le U W i j h he.le).antisymm (preserves_le U W i j h he.ge)

variable [Algebra K A] [Algebra L B] [Algebra L D] [Algebra.IsAlgebraic L D]

/-- Over a finite level a one-sided integrality test for a pair of
conjugate embeddings identifies the values of all fixed elements.
The values of the images of the base field give a common scale. -/
theorem fixed_value_of_integral (g : Gal(A/K)) (t : Gal(B/L))
    (hj : ∀ a, j (algebraMap L D a) = algebraMap L B a)
    (hb : ∀ a, g (i (algebraMap L D a)) = i (algebraMap L D a))
    (hu : ∀ x, j x ∈ W → i x ∈ U) (hv : ∀ x, t (j x) ∈ W → g (i x) ∈ U)
    (x : D) (hx : t (j x) = j x) : U.valuation (g (i x)) = U.valuation (i x) := by
  obtain ⟨n, a, hn, _, ha⟩ := (W.comap j).valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := L) x)
  rw [← map_pow] at ha
  have he : W.valuation (j (x ^ n)) = W.valuation (j (algebraMap L D a)) :=
    (W.valuation_comap_isEquiv j).eq_iff.mpr ha
  have he' : W.valuation (t (j (x ^ n))) = W.valuation (t (j (algebraMap L D a))) := by
    simpa only [map_pow, hx, hj, t.commutes] using he
  have hu' := preserves_value_eq U W i j hu he
  have hv' := preserves_value_eq U W (g.toRingEquiv.toRingHom.comp i)
    (t.toRingEquiv.toRingHom.comp j) hv (x := x ^ n) (y := algebraMap L D a) he'
  change U.valuation (g (i (x ^ n))) = U.valuation (g (i (algebraMap L D a))) at hv'
  rw [hb, ← hu'] at hv'
  simp only [map_pow] at hv'
  exact (pow_left_inj₀ zero_le zero_le hn.ne').mp hv'

end Nyll.NeukirchUchida.Positive
