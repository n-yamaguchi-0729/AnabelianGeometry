/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Rank.IntegralDivisors
public import Nyll.NeukirchUchida.Rigid.GaussBase

/-! # Divisors trivial on a prescribed one-variable subfield -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField AlgebraicCurve

universe u

variable {K : Type u} [Field K] (k : Type*) [Field k] [Algebra k K]
    [Algebra.EssFiniteType k K]

/-- A subfield of strictly smaller dimension can be put in the
coefficient field of a curve. All its elements are then regular at
the chosen place. -/
theorem divisor_trivial_on (M : IntermediateField k K) [Algebra.EssFiniteType k M]
    (h : Algebra.trdeg k M < Algebra.trdeg k K) :
    ∃ V : ValuationSubring K, IsDivisorial k V ∧ ∀ x ∈ M, x ∈ V := by
  have : Algebra.EssFiniteType M K := Algebra.EssFiniteType.of_comp k M K
  have hne : Algebra.trdeg M K ≠ 0 := by
    intro he
    apply h.ne
    rw [← trdeg_add_eq k M (A := K), he, add_zero]
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.mp hne).transcendental
  obtain ⟨F, hf, hd, _, _, _, _⟩ := exists_curve_parameter hx
  obtain ⟨v, hv, _⟩ := place_avoiding (K := K) F Set.finite_empty
  let R := v.ResidueField
  let _ : Algebra k R := ((algebraMap F R).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k M F
  have : FaithfulSMul M F :=
    (faithfulSMul_iff_algebraMap_injective M F).mpr (algebraMap M F).injective
  have he : Algebra.trdeg k R + 1 = Algebra.trdeg k K := by
    rw [← trdeg_add_eq k F, trdeg_eq_zero (R := F), add_zero,
      ← trdeg_add_eq k M (A := F), add_assoc, hd, trdeg_add_eq]
  refine ⟨v.toValuationSubring, ⟨v.ne_top', inferInstanceAs (Algebra k R),
    Algebra.EssFiniteType.comp k F R, he⟩, fun y hy ↦ ?_⟩
  exact v.algebraMap_mem' (algebraMap M F ⟨y, hy⟩)

omit [Algebra.EssFiniteType k K] in
private theorem simple_trdeg_le_one (a : K) : Algebra.trdeg k k⟮a⟯ ≤ 1 := by
  by_cases h : IsAlgebraic k a
  · have : FiniteDimensional k k⟮a⟯ := adjoin.finiteDimensional h.isIntegral
    rw [trdeg_eq_zero]
    exact zero_le
  have hi : AlgebraicIndependent k (fun _ : ULift.{u} Unit ↦ a) :=
    algebraicIndependent_unique_type_iff.mpr h
  have he := Rigid.independent_trdeg hi
  rw [Set.range_const, Cardinal.mk_eq_one] at he
  exact he.le

variable {A : Type*} [Field A] [Finite k] [Algebra K A] [Algebra.IsAlgebraic K A]
    [Algebra k A] [IsScalarTower k K A]

include K in
/-- In dimension at least two a chosen rational function, together with
every element algebraic over it, specializes injectively in a single
divisorial residue field. This statement also covers algebraic constants. -/
theorem horizontal_divisor (hd : 1 < Algebra.trdeg k K) (a : A) :
    ∃ U : ValuationSubring A, IsDivisorial k (U.comap (algebraMap K A)) ∧
      ∀ x : A, IsAlgebraic k⟮a⟯ x → x ∈ U := by
  let D := K⟮a⟯
  have : FiniteDimensional K D := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have : Algebra.EssFiniteType k D := Algebra.EssFiniteType.comp k K D
  have : IsScalarTower k D A := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k K D, ← IsScalarTower.algebraMap_apply K D A,
      IsScalarTower.algebraMap_apply k K A]
  let t : D := ⟨a, mem_adjoin_simple_self K a⟩
  let M := k⟮t⟯
  have : Algebra.EssFiniteType k M := essFiniteType_iff.mpr
    (fg_adjoin_of_finite (Set.finite_singleton _))
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  have ht : 1 < Algebra.trdeg k D := by
    rw [trdeg_finite_level (D := D) k hn]
    rw [hn] at hd
    have h : 1 < n := by exact_mod_cast hd
    exact_mod_cast h
  obtain ⟨V, hv, hM⟩ := divisor_trivial_on k M ((simple_trdeg_le_one k t).trans_lt ht)
  obtain ⟨U, hu⟩ := Horizontal.prolong (A := A) V
  have hin : k⟮a⟯ ≤ M.map (IsScalarTower.toAlgHom k D A) :=
    adjoin_simple_le_iff.mpr ⟨t, mem_adjoin_simple_self k t, rfl⟩
  have hU (y : k⟮a⟯) : algebraMap k⟮a⟯ A y ∈ U := by
    obtain ⟨z, hz, he⟩ := hin y.property
    have h := hM z hz
    rw [← hu] at h
    change (y : A) ∈ U
    rw [← he]
    exact h
  refine ⟨U, (divisorial_iff_level (D := D) k).mpr (by rwa [hu]), fun x hx ↦ ?_⟩
  obtain ⟨m, y, hm, _, he⟩ := U.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
  apply (U.valuation_le_one_iff x).mp
  apply (pow_le_one_iff_of_nonneg zero_le hm.ne').mp
  rw [he]
  exact (U.valuation_le_one_iff _).mpr (hU y)

end Nyll.NeukirchUchida.Positive
