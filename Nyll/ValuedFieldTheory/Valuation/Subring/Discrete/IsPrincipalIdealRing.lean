/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.KrullDimension.PID
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.DVRAlgebraMapMemFinite
import StacksFrontier.RingTheory.Polynomial.EverywhereUnramifiedDegree

/-! # Valuation rings of finite extensions of one-variable function fields -/

@[expose] public section

open scoped IntermediateField.algebraAdjoinAdjoin

private theorem isPrincipalIdealRing_of_mem_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F] (y : F)
    [FiniteDimensional (IntermediateField.adjoin K ({y} : Set F)) F]
    (O : ValuationSubring F) (hK : ∀ k : K, algebraMap K F k ∈ O)
    (hO : O ≠ ⊤) (hy : y ∈ O) (ht : Transcendental K y) :
    IsPrincipalIdealRing O := by
  let R := Algebra.adjoin K ({y} : Set F)
  let E := IntermediateField.adjoin K ({y} : Set F)
  let : IsPrincipalIdealRing R := Polynomial.isPrincipalIdealRing_adjoin K ht
  let S : Subalgebra K F := ⟨O.toSubring.toSubsemiring, hK⟩
  have hR : R ≤ S := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy)
  exact (O.isDiscreteValuationRing_of_algebraMap_mem_of_finite (A := R) (K := E)
    (fun r ↦ hR r.property) hO).toIsPrincipalIdealRing

/-- A proper valuation ring over the constant field of a finite one-variable extension is a PID. -/
theorem ValuationSubring.isPrincipalIdealRing_of_finiteDimensional_adjoin
    {K F : Type*} [Field K] [Field F] [Algebra K F] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (O : ValuationSubring F) (hK : ∀ a : K, algebraMap K F a ∈ O) (hO : O ≠ ⊤) :
    IsPrincipalIdealRing O := by
  have hx : Transcendental K x := by
    intro halg
    let : FiniteDimensional K (IntermediateField.adjoin K ({x} : Set F)) :=
      IntermediateField.adjoin.finiteDimensional halg.isIntegral
    let : FiniteDimensional K F :=
      FiniteDimensional.trans K (IntermediateField.adjoin K ({x} : Set F)) F
    let : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
    apply hO (O.eq_top_of_comap_eq_top (K := K) ?_)
    exact top_unique fun a _ ↦ ValuationSubring.mem_comap.mpr (hK a)
  rcases O.mem_or_inv_mem x with hxO | hxO
  · exact isPrincipalIdealRing_of_mem_transcendental x O hK hO hxO hx
  · have hinv : IntermediateField.adjoin K ({x⁻¹} : Set F) =
        IntermediateField.adjoin K ({x} : Set F) := by
      apply le_antisymm
      · exact IntermediateField.adjoin_simple_le_iff.mpr
          (inv_mem (IntermediateField.mem_adjoin_simple_self K x))
      · apply IntermediateField.adjoin_simple_le_iff.mpr
        simpa only [inv_inv] using inv_mem (IntermediateField.mem_adjoin_simple_self K x⁻¹)
    let : FiniteDimensional (IntermediateField.adjoin K ({x⁻¹} : Set F)) F :=
      hinv.symm ▸ inferInstance
    exact isPrincipalIdealRing_of_mem_transcendental x⁻¹ O hK hO hxO
      (fun h ↦ hx (IsAlgebraic.inv_iff.mp h))
