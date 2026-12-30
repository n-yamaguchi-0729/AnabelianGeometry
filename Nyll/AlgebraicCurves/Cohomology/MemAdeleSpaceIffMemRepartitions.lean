/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

/-!
Adelic families are precisely repartitions, using a divisor bound for their valuations.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.Proofs.Mem_adeleSpace_iff_mem_repartitions

namespace AlgebraicCurve
open _root_.AlgebraicCurve

open WithZero

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Families bounded at every place by the valuation bound of a single divisor. -/
noncomputable def boundedFamilies [HasPrincipalDivisors K F] : Subalgebra F (Place K F → F) where
  carrier := {α | ∃ D : Divisor K F, ∀ v : Place K F, v.adicValuation (α v) ≤ exp (D v)}
  mul_mem' := by
    rintro a b ⟨P, hp⟩ ⟨Q, hq⟩
    refine ⟨P + Q, fun v => ?_⟩
    simpa only [Pi.mul_apply, map_mul, add_apply, exp_add] using
      mul_le_mul' (hp v) (hq v)
  add_mem' := by
    intro a b ha hb
    exact mem_adeleSpace_iff.mp ((adeleSpace K F).add_mem
      (mem_adeleSpace_iff.mpr ha) (mem_adeleSpace_iff.mpr hb))
  algebraMap_mem' f := mem_adeleSpace_iff.mp (diagonal_mem_adeleSpace (K := K) f)

end AlgebraicCurve

open _root_.AlgebraicCurves.Cohomology.Proofs in
open _root_.AlgebraicCurve Mem_adeleSpace_iff_mem_repartitions.AlgebraicCurve WithZero in
theorem _root_.AlgebraicCurve.mem_adeleSpace_iff_mem_repartitions {K F : Type*} [Field K] [Field
    F] [Algebra K F] [HasPrincipalDivisors K F] {α : Place K F → F} :
    α ∈ adeleSpace K F ↔ α ∈ repartitions K F := by
  refine ⟨?_, fun hα => mem_adeleSpace_iff.mpr ?_⟩
  · intro hα
    obtain ⟨D, hD⟩ := mem_adeleSpace_iff.mp hα
    exact mem_repartitions_of_forall_le_exp D α hD
  suffices incl : repartitions K F ≤ boundedFamilies (K := K) (F := F) from incl hα
  apply Algebra.adjoin_le
  intro a ha
  classical
  let bad := {v : Place K F | ¬v.adicValuation (a v) ≤ 1}
  have finite : bad.Finite := ha
  let bound (v : Place K F) := if v ∈ bad then -v.ord (a v) else 0
  have supp : ∀ v, bound v ≠ 0 → v ∈ finite.toFinset := by
    intro v hv
    apply finite.mem_toFinset.mpr
    by_contra h
    exact hv (by simp only [bound, ite_eq_right h])
  refine ⟨Finsupp.onFinset finite.toFinset bound supp, fun v => ?_⟩
  rw [Finsupp.onFinset_apply]
  by_cases hv : v ∈ bad
  · have nz : a v ≠ 0 := by
      intro hz
      change ¬v.adicValuation (a v) ≤ 1 at hv
      apply hv
      rw [hz, map_zero]
      exact zero_le
    simpa only [bound, ite_eq_left hv] using (v.adicValuation_eq_exp_neg_ord nz).le
  · have good : v.adicValuation (a v) ≤ 1 := not_not.mp hv
    simpa only [bound, ite_eq_right hv, exp_zero] using good

end AlgebraicCurves.Cohomology.Proofs.Mem_adeleSpace_iff_mem_repartitions
end ProofImplementation
