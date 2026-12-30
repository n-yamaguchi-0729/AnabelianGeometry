/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGoodTuple
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelGenusSum

/-! # Comparing two ordered auxiliary cells in the same fiber -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {n : ℕ}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)
local notation "cl" => (QuotientAddGroup.mk' (principal (K := K) (F := F)))

/-- Two ordered cells give the same output after including their
respective main points. -/
def CellAgreement (P P' : Place K F) (t u : Fin (n + 1) → Place K F) : Prop :=
  IsPrincipal (tupleDivisor u - (tupleDivisor t + pt[P] - pt[P']))

/-- The alternative theta class when the main point and the auxiliary
point change while the output is held fixed. -/
noncomputable def alternativeClass (P P' : Place K F)
    (t : Fin (n + 1) → Place K F) (Z' : Place K F) : Divisor K F :=
  tupleDivisor t + pt[P] - pt[P'] - pt[Z']

variable [IsCurveOver K F] {X Y : Divisor K F}

/-- A change of theta representative does not affect the reducedness test. -/
theorem reducedStar_iff_of_principal (h : IsPrincipal (X - Y)) :
    ReducedStar X ↔ ReducedStar Y := by
  rw [ReducedStar, ReducedStar, isThetaStar_iff_of_principal h]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro P
  rw [ell_eq_of_isPrincipal_sub (A := X - 2 • pt[P]) (B := Y - 2 • pt[P])
    (by rwa [sub_sub_sub_cancel_right])]

/-- A change of theta representative does not affect the auxiliary
nonvanishing condition either. -/
theorem goodCell_iff_of_principal (h : IsPrincipal (X - Y)) (Z : Place K F) :
    GoodCell X Z ↔ GoodCell Y Z := by
  rw [GoodCell, GoodCell, isThetaStar_iff_of_principal h,
    ell_eq_of_isPrincipal_sub (A := X + pt[Z]) (B := Y + pt[Z])
      (by rwa [add_sub_add_right_eq_sub]),
    ell_eq_of_isPrincipal_sub (A := X - pt[Z]) (B := Y - pt[Z])
      (by rwa [sub_sub_sub_cancel_right])]

variable [IsAlgClosed K]

/-- Over any fixed comparison cell there are only finitely many choices
of the original good cell, even if the comparison class itself is special. -/
theorem finite_source_cell (p P P' : Place K F) (u : Fin (n + 1) → Place K F) :
    {t | GoodTuple t ∧ CellAgreement P P' t u}.Finite := by
  refine (finite_tuple_class_fiber (Fin (n + 1)) p
    (cl (tupleDivisor u) + cl pt[P'] - cl pt[P])).subset ?_
  rintro t ⟨ht, hu⟩
  have he := (QuotientAddGroup.eq_zero_iff _).mpr (mem_principal.mpr hu)
  change cl (tupleDivisor u - (tupleDivisor t + pt[P] - pt[P'])) = 0 at he
  rw [map_sub, map_sub, map_add, sub_eq_zero] at he
  exact ⟨ht.1, by rw [he, sub_add_cancel, add_sub_cancel_right]⟩

/-- Every possible alternative point gives an ordered comparison cell.
Its regularity, reducedness and diagonal condition are read directly on
the ordered tuple, with no choice of an ordering affecting the answer. -/
theorem exists_alternative_cell (hn : n + 1 = genusFF K F)
    {P P' Z' : Place K F} {t : Fin (n + 1) → Place K F}
    (h : OnTheta (alternativeClass P P' t Z')) :
    ∃ u : Fin (n + 1) → Place K F, u 0 = Z' ∧ CellAgreement P P' t u ∧
      (GoodTuple u ↔ ReducedStar (alternativeClass P P' t Z') ∧
        GoodCell (alternativeClass P P' t Z') Z') := by
  obtain ⟨E, he⟩ := (ell_pos_iff_completeLinearSystem_nonempty P _).mp h.2
  have hd := (degree_of_mem_completeLinearSystem he).trans h.1
  obtain ⟨s, hs⟩ := exists_tuple_sum_eq_of_effective (n := n) he.1 (by omega)
  change tupleDivisor s = E at hs
  subst E
  refine ⟨Fin.cons Z' s, Fin.cons_zero _ _, ?_, ?_⟩
  · rw [CellAgreement, tupleDivisor_cons, add_comm pt[Z']]
    rw [show tupleDivisor s + pt[Z'] - (tupleDivisor t + pt[P] - pt[P']) =
      tupleDivisor s - alternativeClass P P' t Z' by unfold alternativeClass; abel]
    exact he.2
  · rw [goodTuple_cons_iff hn, reducedStar_iff_of_principal he.2,
      goodCell_iff_of_principal he.2]

end AlgebraicCurve.Divisor.ThetaCycle
