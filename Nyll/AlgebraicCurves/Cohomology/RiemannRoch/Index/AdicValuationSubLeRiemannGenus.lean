/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.MemAdeleSpaceIffMemRepartitions
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MemRiemannRochSpaceAdicValuationSubLe

/-! # Bounding the difference of adic valuations by the genus -/

public section

namespace AlgebraicCurve

/-- Once the degree exceeds the threshold given by an attaining divisor,
the differential obstruction vanishes. -/
theorem omegaSpace_bot_of_large_degree {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    (E : Divisor K F) (large : γ ≤ Divisor.degree (E - D₀)) : omegaSpace E = ⊥ := by
  have := omegaSpace_finite_of_genusReached h D₀
  by_contra ne
  obtain ⟨φ, member, nonzero⟩ := (Submodule.ne_bot_iff _).mp ne
  have upper := ell_sub_le_indexOfSpecialty E D₀ member nonzero
  rw [indexOfSpecialty_eq_zero_of_genusReached h] at upper
  have := h.isMax (E - D₀)
  omega

/-- Adding a pole at one chosen place removes all differential obstructions. -/
theorem exists_omegaSpace_bot_off_place {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsCurveOver K F] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    (D : Divisor K F) (p : Place K F) :
    ∃ E : Divisor K F, (∀ v, v ≠ p → E v = D v) ∧ omegaSpace E = ⊥ := by
  have : Nonempty (Place K F) := ⟨p⟩
  let n := max 0 (γ + D₀.degree - D.degree)
  let E := D + Finsupp.single p n
  refine ⟨E, fun v neq => ?_, ?_⟩
  · unfold E
    rw [add_apply, Finsupp.single_eq_of_ne neq, add_zero]
  have : Module.Finite K p.ResidueField := IsCurveOver.finiteResidue p
  have one : 1 ≤ (p.deg : ℤ) := by exact_mod_cast (show 1 ≤ p.deg from Module.finrank_pos)
  have large : γ ≤ Divisor.degree (E - D₀) := by
    rw [map_sub, show E = D + Finsupp.single p n from rfl, map_add, Divisor.degree_single]
    have := le_mul_of_one_le_right (show 0 ≤ n from le_max_left _ _) one
    unfold n at this ⊢
    omega
  exact omegaSpace_bot_of_large_degree h E large

theorem exists_forall_adicValuation_sub_le_of_riemannGenusReachedAt {K F :
    Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    (S : Set (Place K F)) {v₀ : Place K F} (hv₀ : v₀ ∉ S) (D : Divisor K F)
    (α : Place K F → F) (hα : {v | v ∈ S ∧ ¬ v.adicValuation (α v) ≤ WithZero.exp (D v)}.Finite) :
    ∃ f : F, ∀ v ∈ S, v.adicValuation (α v - f) ≤ WithZero.exp (D v) := by
  classical
  let bad := {v : Place K F | v ∈ S ∧ ¬ v.adicValuation (α v) ≤ WithZero.exp (D v)}
  let r := bad.indicator α
  have restricted : r ∈ adeleSpace K F := by
    apply mem_adeleSpace_iff_mem_repartitions.mpr
    apply mem_repartitions_of_finite
    apply hα.subset
    intro v outside
    by_contra good
    apply outside
    rw [show r v = 0 from Set.indicator_of_notMem (show v ∉ bad from good) α, map_zero]
    exact zero_le
  obtain ⟨E, agrees, zero⟩ := exists_omegaSpace_bot_off_place h D v₀
  obtain ⟨f, residual⟩ := bounded_correction E ⟨r, restricted⟩ (fun μ hμ => by
    rw [zero, Submodule.mem_bot] at hμ
    rw [hμ, LinearMap.zero_apply])
  refine ⟨f, fun v hv => ?_⟩
  have bound : v.adicValuation (r v - f) ≤ WithZero.exp (E v) := residual v
  rw [agrees v (fun e => hv₀ (e ▸ hv))] at bound
  by_cases high : v ∈ bad
  · rwa [show r v = α v from Set.indicator_of_mem high α] at bound
  rw [show r v = 0 from Set.indicator_of_notMem high α, zero_sub, Valuation.map_neg] at bound
  exact (Valuation.map_sub _ _ _).trans (max_le (by
    by_contra fail
    exact high ⟨hv, fail⟩) bound)

end AlgebraicCurve
