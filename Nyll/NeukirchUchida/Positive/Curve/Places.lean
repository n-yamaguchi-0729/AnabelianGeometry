/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Horizontal.ResidueKummer
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.Curve
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.IsPrincipalIdealRing
public import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-! # The nontrivial valuations over a global function field -/

public section

namespace Nyll.NeukirchUchida.Positive

open IsLocalRing

private theorem finite_mem {K : Type*} [Field K] {k : Type*} [Field k] [Finite k]
    [Algebra k K] (V : ValuationSubring K) (x : k) : algebraMap k K x ∈ V := by
  let := Fintype.ofFinite k
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact V.zero_mem
  have : NeZero (Fintype.card k - 1) :=
    ⟨Nat.sub_ne_zero_of_lt Fintype.one_lt_card⟩
  apply Horizontal.mem_of_pow_mem V (n := Fintype.card k - 1)
  rw [← map_pow, FiniteField.pow_card_sub_one_eq_one x hx, map_one]
  exact V.one_mem

/-- A valuation with finite residue field cannot be refined. -/
theorem no_finer {K : Type*} [Field K] {V W : ValuationSubring K}
    [Finite (ResidueField W)] (h : V ≤ W) : V = W := by
  let := Fintype.ofFinite (ResidueField W)
  let n := Fintype.card (ResidueField W) - 1
  have : NeZero n := ⟨Nat.sub_ne_zero_of_lt Fintype.one_lt_card⟩
  have hs {b : W} (hb : residue W b = 0) : (b : K) ∈ V :=
    V.nonunits_subset (ValuationSubring.nonunits_le_nonunits.mpr h
      (W.coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp hb)))
  apply le_antisymm h
  intro x hx
  let a : W := ⟨x, hx⟩
  by_cases ha : residue W a = 0
  · exact hs ha
  have he : residue W (a ^ n - 1) = 0 := by
    rw [map_sub, map_pow, map_one, FiniteField.pow_card_sub_one_eq_one _ ha, sub_self]
  have hm : x ^ n - 1 ∈ V := hs he
  apply Horizontal.mem_of_pow_mem V (n := n)
  simpa only [sub_add_cancel] using V.add_mem _ _ hm V.one_mem

variable {K A : Type*} [Field K] [Field A] [Algebra K A]
    {U : ValuationSubring A} (k : Type*) [Field k] [Finite k]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

include k in
/-- Every proper valuation ring defines a place of the function field. -/
theorem curve_place (V : ValuationSubring K) (hV : V ≠ ⊤) :
    ∃ v : AlgebraicCurve.Place k K, v.toValuationSubring = V := by
  have := FunctionField.FiniteDimensional.adjoin_algebraMap_X (F := k) (K := K)
  have hv := ValuationSubring.isPrincipalIdealRing_of_finiteDimensional_adjoin
    (K := k) (algebraMap (RatFunc k) K RatFunc.X) V (finite_mem V) hV
  exact ⟨⟨V, finite_mem V, hV, hv⟩, rfl⟩

include k in
/-- Every proper valuation ring gives a place, including the places at infinity. -/
theorem finite_curve_residue (V : ValuationSubring K) (hV : V ≠ ⊤) :
    Finite (ResidueField V) := by
  obtain ⟨v, rfl⟩ := curve_place k V hV
  exact FunctionField.finite_residueField k K v

include k in
/-- Nontrivial valuations on an algebraic extension of a global
function field have no proper nontrivial coarsenings. -/
theorem curve_coatom [Algebra.IsAlgebraic K A] (hU : U ≠ ⊤) : IsCoatom U := by
  refine ⟨hU, fun W hW ↦ ?_⟩
  by_contra h
  have hv : W.comap (algebraMap K A) ≠ ⊤ := fun e ↦ h (W.eq_top_of_comap_eq_top e)
  have := finite_curve_residue k _ hv
  exact hW.ne (ValuationSubring.eq_of_le_of_comap_eq (K := K) hW.le
    (no_finer fun _ hx ↦ hW.le hx))

end Nyll.NeukirchUchida.Positive
