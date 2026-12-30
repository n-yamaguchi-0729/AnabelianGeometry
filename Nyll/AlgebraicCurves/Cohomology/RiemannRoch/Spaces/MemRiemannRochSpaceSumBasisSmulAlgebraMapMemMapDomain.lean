/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.Orders.OrdSumAlgebraMapMulLeOrd

/-!
# Mem riemann Roch Space of sum basis smul algebra Map mem map Domain
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.MemRRSpaceSumBasisSmulAlgebraMap

open AlgebraicCurve

theorem _root_.AlgebraicCurve.mem_riemannRochSpace_of_sum_basis_smul_algebraMap_mem_mapDomain
    (K F K' F' : Type*)
    [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [IsAlgClosed K'] [IsCurveOver K F] [IsCurveOver K' F']
    (lift : Place K F → Place K' F')
    (hlift_ord : ∀ (P : Place K F) (f : F), (lift P).ord (algebraMap F F' f) = P.ord f)
    (hlift_inj : Function.Injective lift)
    (D : Divisor K F) {ι : Type*} (B : ι → K') (hB : LinearIndependent K B)
    (g : ι →₀ F)
    (hmem : (∑ j ∈ g.support, algebraMap K' F' (B j) * algebraMap F F' (g j))
      ∈ LSpace (K := K') (Finsupp.mapDomain lift D)) :
    ∀ j, g j ∈ LSpace (K := K) D := by
  classical
  intro j
  refine mem_lSpace_iff.mpr fun v => ?_
  by_cases hj : g j = 0
  · rw [hj, map_zero]
    exact zero_le
  let s := ∑ i ∈ g.support, algebraMap K' F' (B i) * algebraMap F F' (g i)
  have hg : g ≠ 0 := fun h => hj (by rw [h]; rfl)
  obtain ⟨hs0, hle⟩ :=
    Place.ord_sum_algebraMap_mul_le_ord_of_linearIndependent_of_constantFieldExtension
      K F K' F' lift hlift_ord v B hB g hg
  have hval : (lift v).adicValuation s ≤ WithZero.exp (D v) := by
    have h := mem_lSpace_iff.mp hmem (lift v)
    rwa [Finsupp.mapDomain_apply_of_injective hlift_inj] at h
  calc
    v.adicValuation (g j) = WithZero.exp (-v.ord (g j)) := v.adicValuation_eq_exp_neg_ord hj
    _ ≤ WithZero.exp (-(lift v).ord s) :=
      WithZero.exp_le_exp.mpr (neg_le_neg (hle j (Finsupp.mem_support_iff.mpr hj)))
    _ = (lift v).adicValuation s := ((lift v).adicValuation_eq_exp_neg_ord hs0).symm
    _ ≤ WithZero.exp (D v) := hval
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.MemRRSpaceSumBasisSmulAlgebraMap
end ProofImplementation
