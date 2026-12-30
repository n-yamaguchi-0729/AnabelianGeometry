module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional

/-!
# Place eq of finrank lt two mul ramification Index
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_eq_of_finrank_lt_two_mul_ramificationIndex

open AlgebraicCurve

namespace S09CDZ

section Counting

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F
  F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

theorem place_eq_of_two_mul_le_ramificationIndex {U U' : Place K F'} (hres : U'.restrict F =
  U.restrict F) {m : ℕ}
    (hm : Module.finrank F F' < 2 * m) (hU : m ≤ U.ramificationIndex F) (hU' : m ≤
      U'.ramificationIndex F) : U = U' := by
  classical
  let S : Finset (Place K F') := {U, U'}
  have below (w : Place K F') (hw : w ∈ S) :
      w.restrict F = U.restrict F ∧ m ≤ w.ramificationIndex F := by
    rcases Finset.mem_insert.mp hw with rfl | h
    · exact ⟨rfl, hU⟩
    · rw [Finset.mem_singleton.mp h]
      exact ⟨hres, hU'⟩
  have bound : (∑ _w ∈ S, (m : ℤ)) ≤ (Module.finrank F F' : ℤ) := by
    refine le_trans ?_ (Place.sum_ramificationIndex_mul_inertiaDeg_le_finrank
      (U.restrict F) S (fun w hw => (below w hw).1))
    apply Finset.sum_le_sum
    intro w hw
    have pos := Place.inertiaDeg_pos_of_finiteDimensional (F := F) w
    have term := (below w hw).2.trans (Nat.le_mul_of_pos_right _ pos)
    exact_mod_cast term
  by_contra ne
  have size : S.card = 2 := Finset.card_pair ne
  rw [Finset.sum_const, size, nsmul_eq_mul] at bound
  exact hm.not_ge (by exact_mod_cast bound)

end Counting

end S09CDZ

theorem _root_.AlgebraicCurve.Place.eq_of_finrank_lt_two_mul_ramificationIndex {K F F' : Type*}
  [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F'] {U U' : Place K F'} (hres : U'.restrict F =
  U.restrict F) {m : ℕ} (hm : Module.finrank F F' < 2 * m) (hU : m ≤ U.ramificationIndex F) (hU' :
  m ≤ U'.ramificationIndex F) : U = U' :=
  S09CDZ.place_eq_of_two_mul_le_ramificationIndex hres hm hU hU'
end AlgebraicCurves.Places.Proofs.Place_eq_of_finrank_lt_two_mul_ramificationIndex
end ProofImplementation

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
