/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelUniqueSystem
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTranslate

/-! # Ordered tuples over a fixed multiple of a divisor class -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {I : Type*} [Fintype I]

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)
local notation "cl" => (QuotientAddGroup.mk' (principal (K := K) (F := F)))

/-- The divisor of an ordered tuple, with its full multiplicities. -/
noncomputable def tupleDivisor (t : I → Place K F) : Divisor K F :=
  ∑ i, pt[t i]

theorem tupleDivisor_nonneg (t : I → Place K F) : 0 ≤ tupleDivisor t :=
  Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one

theorem point_le_tupleDivisor (t : I → Place K F) (i : I) :
    pt[t i] ≤ tupleDivisor t :=
  Finset.single_le_sum (f := fun j => pt[t j])
    (fun _ _ => Finsupp.single_nonneg.mpr zero_le_one) (Finset.mem_univ i)

/-- A fixed effective divisor admits only finitely many ordered presentations. -/
theorem finite_tupleDivisor_fiber (I : Type*) [Fintype I] (E : Divisor K F) :
    {t : I → Place K F | tupleDivisor t = E}.Finite := by
  refine (Set.Finite.pi' (t := fun _ : I => (E.support : Set (Place K F)))
    (fun _ => E.support.finite_toSet)).subset ?_
  intro t ht i
  change tupleDivisor t = E at ht
  subst E
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  have h := point_le_tupleDivisor t i (t i)
  rw [Finsupp.single_eq_same] at h
  omega

variable [IsAlgClosed K] [IsCurveOver K F]

/-- Over any given class the tuples whose divisor has a unique
effective representative form a finite set. -/
theorem finite_tuple_class_fiber (I : Type*) [Fintype I] (p : Place K F) (c : Pic K F) :
    {t : I → Place K F | ell (tupleDivisor t) = 1 ∧ cl (tupleDivisor t) = c}.Finite := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective principal c
  by_cases hd : ell D = 1
  · obtain ⟨E, -, he⟩ := (ell_eq_one_iff_unique_representative p D).mp hd
    refine (finite_tupleDivisor_fiber I E).subset ?_
    rintro t ⟨-, ht⟩
    apply he
    refine ⟨tupleDivisor_nonneg t, mem_principal.mp ((QuotientAddGroup.eq_zero_iff _).mp ?_)⟩
    exact (map_sub cl _ _).trans (sub_eq_zero.mpr ht)
  · refine Set.finite_empty.subset ?_
    rintro t ⟨h, ht⟩
    have hp : IsPrincipal (tupleDivisor t - D) :=
      mem_principal.mp ((QuotientAddGroup.eq_zero_iff _).mp
        ((map_sub cl _ _).trans (sub_eq_zero.mpr ht)))
    exact (hd ((ell_eq_of_isPrincipal_sub hp).symm.trans h)).elim

variable [Algebra.EssFiniteType K F]

/-- Even for an inseparable coefficient, prescribing a nonzero multiple
of the class leaves only finitely many nonspecial tuples. -/
theorem finite_tuple_multiple_fiber (I : Type*) [Fintype I] (p : Place K F)
    (m : ℕ) (hm : m ≠ 0) (c : Pic K F) :
    {t : I → Place K F | ell (tupleDivisor t) = 1 ∧ m • cl (tupleDivisor t) = c}.Finite := by
  have h := (finite_pic_multiplication_fiber m hm c).biUnion
    fun z _ => finite_tuple_class_fiber I p z
  refine h.subset ?_
  rintro t ⟨ht, hc⟩
  exact Set.mem_iUnion.mpr ⟨cl (tupleDivisor t), Set.mem_iUnion.mpr ⟨hc, ht, rfl⟩⟩

end AlgebraicCurve.Divisor.ThetaCycle
