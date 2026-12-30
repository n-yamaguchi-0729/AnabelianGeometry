/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Lifting independent residues over compatible coefficient fields -/

public section

namespace ValuationSubring

open IsLocalRing IntermediateField MvPolynomial

variable {K : Type*} [Field K] (k : Type*) [Field k] [Algebra k K]
    {V : ValuationSubring K}

/-- Lift an arbitrary independent family in a residue field.
The lifts generate a trivially valued field. Explicit coefficient
maps allow both prime fields and arbitrary compatible scalars. -/
theorem independent_residue_lifts {ι : Type*} [Algebra k V] [Algebra k (ResidueField V)]
    (f : V →ₐ[k] K) (hf : ∀ a, f a = (a : K))
    (s : V →ₐ[k] ResidueField V) (hs : ∀ a, s a = residue V a)
    {u : ι → V} (h : AlgebraicIndependent k (s ∘ u)) :
    AlgebraicIndependent k (f ∘ u) ∧
      V.valuation.IsTrivialOn (adjoin k (Set.range (f ∘ u))) := by
  have hi : AlgebraicIndependent k u := AlgebraicIndependent.of_comp s h
  have inj : Function.Injective f := by
    intro a b he
    rw [hf, hf] at he
    exact Subtype.ext he
  have hv (p : MvPolynomial ι k) (hp : p ≠ 0) :
      V.valuation (aeval (f ∘ u) p) = 1 := by
    have hn := h.ne hp
    rw [map_zero] at hn
    change aeval (fun i ↦ s (u i)) p ≠ 0 at hn
    change V.valuation (aeval (fun i ↦ f (u i)) p) = 1
    rw [← comp_aeval_apply u s, hs] at hn
    rw [← comp_aeval_apply u f, hf]
    exact (V.valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp hn)
  refine ⟨hi.map (f := f) inj.injOn, .of_le_one _ ?_⟩
  intro y
  obtain ⟨p, q, hy⟩ := (mem_adjoin_range_iff k _ _).mp y.property
  change V.valuation (y : K) ≤ 1
  rw [hy, map_div₀]
  by_cases hp : p = 0
  · rw [hp, map_zero, map_zero, zero_div]
    exact zero_le
  by_cases hq : q = 0
  · rw [hq, map_zero, map_zero, div_zero]
    exact zero_le
  rw [hv p hp, hv q hq, div_one]

/-- At a nontrivial valuation, reduction strictly lowers finite
transcendence degree when the coefficient maps are compatible. -/
theorem trdeg_residue_lt_of_compatible [FinTrdeg k K] [Algebra k V] [Algebra k (ResidueField V)]
    (f : V →ₐ[k] K) (hf : ∀ a, f a = (a : K))
    (s' : V →ₐ[k] ResidueField V) (hsr : ∀ a, s' a = residue V a)
    (hn : V ≠ ⊤) :
    Algebra.trdeg k (ResidueField V) < Algebra.trdeg k K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (ResidueField V)
  choose u hu using fun i : s ↦ residue_surjective i.val
  have hs' : AlgebraicIndependent k (s' ∘ u) := by
    change AlgebraicIndependent k (fun i ↦ s' (u i))
    simp_rw [hsr, hu]
    exact hs.1
  obtain ⟨hi, ht⟩ := independent_residue_lifts k f hf s' hsr hs'
  by_contra! he
  have hb := hi.isTranscendenceBasis_of_trdeg_le (trdeg_lt_aleph0 k K)
    (he.trans_eq hs.cardinalMk_eq_trdeg.symm)
  have := hb.isAlgebraic_field
  apply hn
  apply top_unique
  intro y _
  by_cases hy : y = 0
  · exact hy ▸ V.zero_mem
  apply (V.valuation_le_one_iff _).mp
  exact le_of_not_gt fun h ↦ Valuation.transcendental_of_ne_one
    (IntermediateField.adjoin k (Set.range (f ∘ u))) y hy h.ne'
    (Algebra.IsAlgebraic.isAlgebraic _)

end ValuationSubring
