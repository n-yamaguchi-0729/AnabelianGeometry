/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaGeneralComparison
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDegreeOne

/-! # Generic conditions on the prescribed auxiliary array -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {k : ℕ}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- Generic conditions needed to choose a reserved block and then recover the
original entries of that block from the main equations. -/
def RegularSource (P : Fin 3 → Place K F) (t : BlockCoordinates k → Place K F) : Prop :=
  (∀ d, GoodTuple (cellTuple t d)) ∧
    (∀ i b j, ell (tupleDivisor (blockPoints t i b j)) = 1) ∧
    Function.Injective (auxiliaryPoint t) ∧
    ∀ d, ell (pt[P d.1] + pt[auxiliaryPoint t d]) = 1

variable [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]

/-- In genus at least two, adding a general point to any specified point
gives a divisor with no moving part. -/
theorem eventually_pair_ell_one (P : Place K F) (hg : 2 ≤ genusFF K F) :
    ∀ᶠ Z in cofinite, ell (pt[P] + pt[Z]) = 1 := by
  obtain ⟨W, hw⟩ := exists_isCanonicalClass P
  have hp := ell_single_le_one_of_genus_pos P (by omega)
  have hh := (ell_pos_iff_completeLinearSystem_nonempty P pt[P]).mpr
    ⟨_, mem_own_completeLinearSystem (Finsupp.single_nonneg.mpr zero_le_one)⟩
  have hr := hw.riemannRoch P pt[P]
  rw [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, one_mul] at hr
  obtain ⟨E, he⟩ := (ell_pos_iff_completeLinearSystem_nonempty P (W - pt[P])).mp (by omega)
  filter_upwards [E.support.eventually_cofinite_notMem] with Z hZ
  have ht := ell_sub_point_lt_of_avoids Z he (Finsupp.notMem_support_iff.mp hZ)
  have hl := ell_le_ell_sub_single_add_deg (W - pt[P]) Z
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at hl
  have hs := hw.riemannRoch P (pt[P] + pt[Z])
  rw [← sub_sub, map_add, degree_single, degree_single,
    IsCurveOver.deg_eq_one_of_isAlgClosed P, IsCurveOver.deg_eq_one_of_isAlgClosed Z,
    Nat.cast_one, one_mul] at hs
  omega

/-- The chosen block and all exceptional comparisons can be decided after
the source is chosen, since all choices of blocks are simultaneously general. -/
theorem eventually_regular_source (P : Fin 3 → Place K F) (hk : k + 2 = genusFF K F) :
    ∀ᶠ t : BlockCoordinates k → Place K F in indexedCofinite _, RegularSource P t := by
  have h₁ : ∀ᶠ t : BlockCoordinates k → Place K F in indexedCofinite _,
      ∀ i b j, ell (tupleDivisor (blockPoints t i b j)) = 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => eventually_all.mpr fun j => ?_
    let f (r : Fin (k + 2)) : BlockCoordinates k := (blockCell i b j r, 0)
    have hf : Function.Injective f := fun _ _ h =>
      blockCell_injective_right i b j (congrArg Prod.fst h)
    exact eventually_indexed_subtuple (P i) f hf
      (p := fun s => ell (tupleDivisor s) = 1)
      (fun t ht => (DivisorFamily.ordered_divisor (P i) (t := t) ht).ell_eq (P i) 1)
      (eventually_ell_tuple_eq_one (P i) _ hk.le)
  have h₂ : ∀ᶠ t : BlockCoordinates k → Place K F in indexedCofinite _,
      Function.Injective (auxiliaryPoint t) := by
    rw [eventually_indexed_iff]
    refine (eventually_tuple_injective _).mono ?_
    intro t ht d e he
    have he' : (d, (0 : Fin (k + 2))) = (e, 0) :=
      (Fintype.equivFin (BlockCoordinates k)).injective (ht he)
    have h₁ := congrArg Prod.fst he'
    exact h₁
  have h₃ : ∀ᶠ t : BlockCoordinates k → Place K F in indexedCofinite _,
      ∀ d, ell (pt[P d.1] + pt[auxiliaryPoint t d]) = 1 :=
    eventually_all.mpr fun d => eventually_indexed_coord (d, 0)
      (eventually_pair_ell_one (P d.1) (by omega))
  exact (eventually_all_cells_good (P 0) hk).and (h₁.and (h₂.and h₃))

end AlgebraicCurve.Divisor.ThetaCycle
