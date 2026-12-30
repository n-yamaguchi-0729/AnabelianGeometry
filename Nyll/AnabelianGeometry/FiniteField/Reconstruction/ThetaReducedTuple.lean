/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCellTuple
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCycleSupport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionZeroDivisor

/-! # Reduced regular theta classes in ordered point coordinates -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {I : Type*} [Fintype I]

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- A point not in the range of the tuple has coefficient zero. -/
theorem tupleDivisor_apply_of_notMem {t : I → Place K F} {P : Place K F}
    (h : P ∉ Set.range t) : tupleDivisor t P = 0 := by
  rw [tupleDivisor, sum_apply]
  exact Finset.sum_eq_zero fun i _ =>
    Finsupp.single_eq_of_ne (fun h' => h ⟨i, h'.symm⟩)

/-- An injective tuple has coefficient one at each of its points. -/
theorem tupleDivisor_apply_of_injective {t : I → Place K F}
    (hi : Function.Injective t) (i : I) : tupleDivisor t (t i) = 1 := by
  rw [tupleDivisor, sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact Finsupp.single_eq_same
  · intro j _ hj
    exact Finsupp.single_eq_of_ne (hi.ne hj.symm)

/-- A tuple lists distinct points exactly when its divisor is reduced. -/
theorem tupleDivisor_le_one_iff (t : I → Place K F) :
    (∀ P, tupleDivisor t P ≤ 1) ↔ Function.Injective t := by
  classical
  constructor
  · intro h i j hij
    by_contra hne
    have hle : ∑ k ∈ ({i, j} : Finset I), pt[t k] ≤ tupleDivisor t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finsupp.single_nonneg.mpr zero_le_one)
    rw [Finset.sum_pair hne, hij] at hle
    have hs := (hle (t j)).trans (h (t j))
    rw [add_apply, Finsupp.single_eq_same] at hs
    omega
  · intro hi P
    by_cases h : P ∈ Set.range t
    · obtain ⟨i, rfl⟩ := h
      exact (tupleDivisor_apply_of_injective hi i).le
    · exact (tupleDivisor_apply_of_notMem h).le.trans zero_le_one

variable [IsAlgClosed K] [IsCurveOver K F] {D E : Divisor K F}

/-- A regular class is reduced exactly when its representative has no
coefficient greater than one. -/
theorem reducedStar_iff_coeff_le_one (h : IsThetaStar D) (he : E ∈ completeLinearSystem D) :
    ReducedStar D ↔ ∀ v, E v ≤ 1 := by
  have h0 (v : Place K F) : (0 : Divisor K F) ≤ 2 • pt[v] := by
    rw [two_smul]
    exact add_nonneg (Finsupp.single_nonneg.mpr zero_le_one)
      (Finsupp.single_nonneg.mpr zero_le_one)
  constructor
  · intro hr v
    by_contra! hlt
    have hs := effective_sub_points he.1 v (n := 2) (by omega)
    have hm := (sub_mem_completeLinearSystem_iff D (2 • pt[v]) E
      (h0 v)).mpr
        ⟨he, sub_nonneg.mp hs⟩
    have hp := (ell_pos_iff_completeLinearSystem_nonempty v _).mpr ⟨_, hm⟩
    rw [hr.2 v] at hp
    exact lt_irrefl _ hp
  · intro hc
    refine ⟨h, fun v => ?_⟩
    by_contra hne
    obtain ⟨B, hb⟩ := (ell_pos_iff_completeLinearSystem_nonempty v _).mp
      (Nat.pos_of_ne_zero hne)
    obtain ⟨hB, hle⟩ := add_mem_completeLinearSystem_of_sub
      (h0 v) hb
    rw [((ell_eq_one_iff_unique_representative v _).mp h.2).unique hB he] at hle
    have hs := (hle v).trans (hc v)
    rw [two_smul, add_apply, Finsupp.single_eq_same] at hs
    omega

/-- A regular theta class represented by ordered points is reduced
precisely when that tuple is injective. -/
theorem reducedStar_iff_injective (h : IsThetaStar D) {t : I → Place K F}
    (ht : tupleDivisor t ∈ completeLinearSystem D) :
    ReducedStar D ↔ Function.Injective t :=
  (reducedStar_iff_coeff_le_one h ht).trans (tupleDivisor_le_one_iff t)

end AlgebraicCurve.Divisor.ThetaCycle
