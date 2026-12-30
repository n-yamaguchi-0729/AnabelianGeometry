/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Dimension
public import Nyll.NeukirchUchida.Horizontal.Cover
public import Nyll.NeukirchUchida.Transcendental

/-!
# Horizontal divisors in characteristic zero

A given transcendental parameter can be specialized to every rational value.
Any finite collection of nonzero functions reduces to units simultaneously
outside finitely many of those values.
-/

@[expose] public section

namespace Nyll.NeukirchUchida.Horizontal

open Filter IsLocalRing WithZero

variable {K : Type*} [Field K] [CharZero K]

/-- A normalized discrete valuation trivial on the rationals, with finitely
generated residue field of transcendence degree one less. -/
def IsHorizontalDivisor (v : Valuation K ℤᵐ⁰) : Prop :=
  Function.Surjective v ∧ v.IsTrivialOn ℚ ∧
    ∃ _ : CharZero (ResidueField v.valuationSubring),
      Algebra.EssFiniteType ℚ (ResidueField v.valuationSubring) ∧
        Algebra.trdeg ℚ (ResidueField v.valuationSubring) + 1 = Algebra.trdeg ℚ K

/-- Horizontal divisors on a curve have number fields as residue fields. -/
theorem IsHorizontalDivisor.numberField {v : Valuation K ℤᵐ⁰} (hv : IsHorizontalDivisor v)
    (hK : Algebra.trdeg ℚ K = 1) : NumberField (ResidueField v.valuationSubring) := by
  obtain ⟨_, _, hchar, hfg, hdeg⟩ := hv
  apply numberField_of_trdeg_zero
  exact Cardinal.add_one_inj.mp ((hdeg.trans hK).trans (zero_add 1).symm)

variable [Algebra.EssFiniteType ℚ K]

/-- Choose distinct horizontal divisors over all rational values of a parameter.
Every nonzero element is a unit at all but finitely many members of the family. -/
theorem exists_divisors_above {t : K} (ht : Transcendental ℚ t) :
    ∃ v : ℚ → Valuation K ℤᵐ⁰, Function.Injective (fun c ↦ (v c).valuationSubring) ∧
      (∀ c, IsHorizontalDivisor (v c) ∧ v c (t - algebraMap ℚ K c) < 1) ∧
      ∀ x : K, x ≠ 0 → ∀ᶠ c in cofinite, v c x = 1 := by
  obtain ⟨k, hk, hdeg, alg, htower, hfin, hX⟩ := exists_curve_parameter ht
  obtain ⟨v, hinj, hv, hu⟩ := exists_valuations_over_line k K
  have hi := (algebraMap ℚ k).injective
  refine ⟨v ∘ algebraMap ℚ k, hinj.comp hi, fun c ↦ ?_,
    fun x hx ↦ hi.tendsto_cofinite.eventually (hu x hx)⟩
  obtain ⟨hsurj, htriv, hval, a, hf⟩ := hv (algebraMap ℚ k c)
  obtain ⟨hchar, hfg, he⟩ := finiteExtension_trdeg k (ResidueField
    (v (algebraMap ℚ k c)).valuationSubring)
  rw [Cardinal.lift_id, Cardinal.lift_id] at he
  refine ⟨⟨hsurj, .of_le_one _ ?_, hchar, hfg, ?_⟩, ?_⟩
  · intro q
    rw [IsScalarTower.algebraMap_apply ℚ k K]
    exact Valuation.IsTrivialOn.valuation_algebraMap_le_one (v (algebraMap ℚ k c)) _
  · exact (congrArg (· + 1) he).trans hdeg
  · rw [hX, ← IsScalarTower.algebraMap_apply] at hval
    exact hval

/-- Simultaneous good reduction for any finite set of nonzero elements,
even after excluding finitely many valuation rings. -/
theorem exists_divisor_avoiding (hK : Algebra.trdeg ℚ K ≠ 0)
    {s : Set K} (hs : s.Finite) (h0 : 0 ∉ s)
    {bad : Set (ValuationSubring K)} (hb : bad.Finite) :
    ∃ v : Valuation K ℤᵐ⁰, IsHorizontalDivisor v ∧
      v.valuationSubring ∉ bad ∧ ∀ x ∈ s, v x = 1 := by
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.mp hK).transcendental
  obtain ⟨v, hi, hv, hu⟩ := exists_divisors_above ht
  have hgood : ∀ᶠ c in cofinite, ∀ x ∈ s, v c x = 1 :=
    (eventually_all_finite hs).mpr fun x hx ↦ hu x (fun h ↦ h0 (h ▸ hx))
  have hbad : ∀ᶠ V in cofinite, V ∉ bad := hb.eventually_cofinite_notMem
  obtain ⟨c, hc, hc'⟩ := ((hi.tendsto_cofinite.eventually hbad).and hgood).exists
  exact ⟨v c, (hv c).1, hc, hc'⟩

end Nyll.NeukirchUchida.Horizontal
