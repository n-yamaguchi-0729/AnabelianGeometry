/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.IndependentValues
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Residues of full-rank valuations

A lift of a transcendental residue generates a trivially valued subfield
of positive transcendence degree. This is impossible at full value rank.
-/

public section

namespace Nyll.NeukirchUchida.Horizontal

open IsLocalRing IntermediateField Polynomial

variable {K : Type*} [Field K] [CharZero K] {V : ValuationSubring K}
    [CharZero (ResidueField V)]

private theorem unit_aeval {a : V} (ha : Transcendental ℚ (residue V a))
    {p : ℚ[X]} (hp : p ≠ 0) : V.valuation (aeval (a : K) p) = 1 := by
  have := isTrivialOn_rat V
  have h := (transcendental_iff_injective.mp ha).ne hp
  rw [map_zero, ← (residue V).toRatAlgHom_apply, aeval_algHom_apply,
    RingHom.toRatAlgHom_apply, residue_ne_zero_iff_isUnit, V.valuation_eq_one_iff] at h
  change V.valuation (aeval (V.subtype.toRatAlgHom a) p) = 1
  rw [aeval_algHom_apply]
  exact h

private theorem lift_transcendental {a : V} (ha : Transcendental ℚ (residue V a)) :
    Transcendental ℚ (a : K) ∧ V.valuation.IsTrivialOn ℚ⟮(a : K)⟯ := by
  refine ⟨fun ⟨p, hp, he⟩ ↦ ?_, Valuation.IsTrivialOn.of_le_one _ ?_⟩
  · have h := unit_aeval ha hp
    rw [he, map_zero] at h
    exact zero_ne_one h
  intro x
  obtain ⟨p, q, hx⟩ := (mem_adjoin_simple_iff ℚ _).mp x.property
  change V.valuation (x : K) ≤ 1
  rw [hx]
  by_cases hp : p = 0
  · simp only [hp, map_zero, zero_div, zero_le]
  by_cases hq : q = 0
  · simp only [hq, map_zero, div_zero, zero_le]
  rw [map_div₀, unit_aeval ha hp, unit_aeval ha hq, div_one]

/-- Full value rank forces algebraic residue field in characteristic zero. -/
theorem ValueIndependent.algebraicResidue {d : ℕ} {u : Fin d → Kˣ}
    (h : ValueIndependent V u) (hd : Algebra.trdeg ℚ K ≤ d) :
    Algebra.IsAlgebraic ℚ (ResidueField V) := by
  constructor
  intro z
  obtain ⟨a, rfl⟩ := residue_surjective z
  by_contra hn
  obtain ⟨ha, hv⟩ := lift_transcendental hn
  let E := ℚ⟮(a : K)⟯
  let x : E := ⟨a, mem_adjoin_simple_self _ _⟩
  have hx : Transcendental ℚ x :=
    (transcendental_algebraMap_iff (algebraMap E K).injective).mp ha
  have hE : 1 ≤ Algebra.trdeg ℚ E :=
    Cardinal.one_le_iff_ne_zero.mpr (trdeg_ne_zero_iff.mpr ⟨x, hx⟩)
  have hK : d ≤ Algebra.trdeg E K := by
    simpa using (h.algebraicIndependent E).lift_cardinalMk_le_trdeg
  rw [← trdeg_add_eq ℚ E] at hd
  have ht := (add_le_add hE hK).trans hd
  rw [add_comm] at ht
  simp only [Cardinal.natCast_add_one_le_iff, lt_self_iff_false] at ht

end Nyll.NeukirchUchida.Horizontal
