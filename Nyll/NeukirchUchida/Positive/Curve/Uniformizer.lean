/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.Places

/-! # A value on a function field not divisible by a prescribed prime -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsAlgebraic F A]
    (k : Type*) [Field k] [Finite k] [Algebra k F] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FunctionField k F]

include k in
/-- The valuation of a uniformizer stays outside the group of ℓ-th
powers of values of base elements, measured in any algebraic extension. -/
theorem indivisible_value (U : ValuationSubring A) (hu : U ≠ ⊤) {ℓ : ℕ} (hp : ℓ.Prime) :
    ∃ a : F, a ≠ 0 ∧
      ∀ b : F, U.valuation (algebraMap F A (b ^ ℓ)) ≠ U.valuation (algebraMap F A a) := by
  obtain ⟨v, hv⟩ := curve_place k (U.comap (algebraMap F A))
    (fun h ↦ hu (U.eq_top_of_comap_eq_top h))
  have he : (U.valuation.comap (algebraMap F A)).IsEquiv v.adicValuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, v.adicValuation_valuationSubring, hv]
    ext x
    exact (Valuation.mem_valuationSubring_iff _ _).trans (U.valuation_le_one_iff _)
  obtain ⟨a, ha⟩ := v.exists_ord_eq_one
  refine ⟨a, fun e ↦ zero_ne_one (v.ord_zero.symm.trans (e ▸ ha)), fun b hb ↦ ?_⟩
  have h : v.ord (b ^ ℓ) = 1 := (congrArg (fun x ↦ -WithZero.log x)
    (he.eq_iff.mp (show (U.valuation.comap (algebraMap F A)) (b ^ ℓ) =
      (U.valuation.comap (algebraMap F A)) a from hb))).trans ha
  rw [← zpow_natCast, v.ord_zpow] at h
  have hdiv : (ℓ : ℤ) ∣ 1 := ⟨v.ord b, h.symm⟩
  exact hp.not_dvd_one (by exact_mod_cast hdiv)

end Nyll.NeukirchUchida.Positive
