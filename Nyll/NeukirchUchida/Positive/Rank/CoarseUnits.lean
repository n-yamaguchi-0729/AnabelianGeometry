/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.IntegralValues
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Independent units in the kernel of a coarsening -/

public section

namespace Nyll.NeukirchUchida.Positive

open Horizontal Module

variable {K : Type*} [Field K] {V W : ValuationSubring K} {d r : ℕ}

/-- The kernel of the surjective map of integral value lattices
produces as many independent units as the loss in rational rank. -/
theorem independent_coarse_units (h : V ≤ W) (b : ValueBasis V d) (c : ValueBasis W r) :
    ∃ e : ℕ, r + e = d ∧ ∃ x : Fin e → Kˣ, ValueIndependent V x ∧
      ∀ i, x i ∈ W.unitGroup := by
  have hk : LinearMap.ker b.value ≤ LinearMap.ker c.value := by
    intro a ha
    exact (c.zero_iff a.toMul).mpr (ValuationSubring.unitGroup_le_unitGroup.mpr h
      ((b.zero_iff a.toMul).mp ha))
  let f := b.value.liftOfSurjective b.surjective ⟨c.value, hk⟩
  have hf (a : Additive Kˣ) : f (b.value a) = c.value a :=
    LinearMap.equivOfSurjective_apply b.surjective hk
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨a, rfl⟩ := c.surjective y
    exact ⟨b.value a, hf a⟩
  have he : r + finrank ℤ (LinearMap.ker f) = d := by
    have eq := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
    rw [(f.quotKerEquivOfSurjective hs).finrank_eq] at eq
    simpa only [finrank_pi, Fintype.card_fin] using eq
  let y := finBasis ℤ (LinearMap.ker f)
  choose u hu using fun i ↦ b.surjective (y i).val
  refine ⟨_, he, fun i ↦ (u i).toMul, ?_, fun i ↦ ?_⟩
  · intro m hm
    have hz := (b.zero_iff _).mpr hm
    simp only [ofMul_prod, ofMul_zpow, ofMul_toMul, map_sum, map_smul, hu] at hz
    apply Fintype.linearIndependent_iff.mp y.linearIndependent m
    apply Subtype.ext
    change (LinearMap.ker f).subtype (∑ i, m i • y i) = 0
    rw [map_sum]
    simp only [map_smul]
    exact hz
  · rw [← c.zero_iff, ofMul_toMul, ← hf, hu]
    exact (y i).property

end Nyll.NeukirchUchida.Positive
