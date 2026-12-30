/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGenericTuple
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCellEvaluation

/-! # Generic ordered cells and the criterion for a good cell -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [IsCurveOver K F] {n : ℕ} {X : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- The g coordinates of one cell are all distinct and their sum
has a unique effective representative. The first coordinate acts as Z. -/
def GoodTuple (u : Fin (n + 1) → Place K F) : Prop :=
  ell (tupleDivisor u) = 1 ∧ Function.Injective u

omit [IsAlgClosed K] [IsCurveOver K F] in
private theorem tuple_cons_add (Z : Place K F) (t : Fin n → Place K F) :
    tupleDivisor (Fin.cons Z t) = tupleDivisor t + pt[Z] := by
  rw [tupleDivisor_cons, add_comm]

private theorem ell_eq_one_of_add_point (h : 0 ≤ X) {Z : Place K F}
    (hz : ell (X + pt[Z]) = 1) : ell X = 1 := by
  have : Module.Finite K (LSpace (X + pt[Z])) :=
    Module.finite_of_finrank_pos (show 0 < ell (X + pt[Z]) by omega)
  have hle : ell X ≤ ell (X + pt[Z]) := Submodule.finrank_mono
    (lSpace_mono (le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)))
  have hp := (ell_pos_iff_completeLinearSystem_nonempty Z X).mpr
    ⟨X, mem_own_completeLinearSystem h⟩
  omega

/-- In ordered coordinates the auxiliary diagonal and reducedness tests
are exactly the conditions on the entire ordered tuple. -/
theorem goodTuple_cons_iff (hn : n + 1 = genusFF K F)
    (Z : Place K F) (t : Fin n → Place K F) :
    GoodTuple (Fin.cons Z t) ↔
      ReducedStar (tupleDivisor t) ∧ GoodCell (tupleDivisor t) Z := by
  have hm := mem_own_completeLinearSystem (tupleDivisor_nonneg t)
  rw [GoodTuple, tuple_cons_add, Fin.cons_injective_iff]
  constructor
  · rintro ⟨he, hz, hi⟩
    have hx : IsThetaStar (tupleDivisor t) := by
      refine ⟨?_, ell_eq_one_of_add_point (tupleDivisor_nonneg t) he⟩
      rw [show degree (tupleDivisor t) = n from degree_sum_geometric_points t]
      omega
    have hs := ell_sub_point_lt_of_avoids Z hm (tupleDivisor_apply_of_notMem hz)
    rw [hx.2] at hs
    exact ⟨(reducedStar_iff_injective hx hm).mpr hi, hx, he, by omega⟩
  · rintro ⟨hr, -, he, hz⟩
    refine ⟨he, ?_, (reducedStar_iff_injective hr.1 hm).mp hr⟩
    rintro ⟨i, rfl⟩
    have h' := (sub_mem_completeLinearSystem_iff _ _ _
      (Finsupp.single_nonneg.mpr zero_le_one)).mpr ⟨hm, point_le_tupleDivisor t i⟩
    have hp := (ell_pos_iff_completeLinearSystem_nonempty (t i) _).mpr ⟨_, h'⟩
    rw [hz] at hp
    exact lt_irrefl _ hp

variable [Algebra.EssFiniteType K F]

/-- Generic choices of all g coordinates give good ordered cells. -/
theorem eventually_goodTuple (p : Place K F) (hn : n + 1 = genusFF K F) :
    ∀ᶠ t : Fin (n + 1) → Place K F in tupleCofinite (n + 1), GoodTuple t := by
  filter_upwards [eventually_ell_tuple_eq_one p _ hn.le, eventually_tuple_injective _]
    with t he hi
  exact ⟨he, hi⟩

end AlgebraicCurve.Divisor.ThetaCycle
