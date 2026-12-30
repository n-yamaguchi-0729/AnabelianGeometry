/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensFinsetSubsetEllSubSumSingleEqZero

/-! # A test divisor for the stabilizer of the theta locus -/

@[expose] public section

namespace AlgebraicCurve.Divisor

universe u v

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]

theorem effective_zero [∀ v : Place K F, v.FiniteResidue] {E : Divisor K F}
    (eff : 0 ≤ E) (deg : E.degree = 0) : E = 0 := by
  by_contra ne
  have pos : 0 < E.degree := by
    rw [degree_eq_sum]
    refine Finset.sum_pos (fun v hv => ?_) (Finsupp.support_nonempty_iff.mpr ne)
    have : Module.Finite K v.ResidueField := Place.FiniteResidue.finite
    have p : 0 < v.deg := Module.finrank_pos
    exact mul_pos (lt_of_le_of_ne (eff v) (Finsupp.mem_support_iff.mp hv).symm)
      (Int.natCast_pos.mpr p)
  exact pos.ne deg.symm

theorem principal_of_section [IsCurveOver K F] {D : Divisor K F}
    (deg : D.degree = 0) (pos : 0 < ell D) : D ∈ principal (K := K) (F := F) := by
  have : Nontrivial (LSpace D) := Module.nontrivial_of_finrank_pos pos
  obtain ⟨s, ns⟩ := exists_ne (0 : LSpace D)
  have nz : (s : F) ≠ 0 := fun e => ns (Subtype.ext e)
  obtain ⟨P, coeff, zero⟩ := HasPrincipalDivisors.exists_divisor (K := K) (s : F) nz
  have le : -D ≤ P := fun v => by
    rw [neg_apply, coeff]
    exact (mem_lSpace_iff_ord.mp s.property).resolve_left nz v
  have eq := effective_zero (sub_nonneg.mpr le) (by rw [map_sub, zero, map_neg, deg, neg_zero,
    sub_zero])
  have mem : P ∈ principal (K := K) (F := F) := mem_principal.mpr ⟨s, nz, coeff⟩
  rw [sub_eq_zero.mp eq] at mem
  simpa only [neg_neg] using neg_mem mem

theorem mem_principal_of_forall_ell_pos_add
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (Kc : Divisor K F) (g : ℕ)
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g)
    (ξ : Divisor K F) (hξ : Divisor.degree ξ = 0)
    (h : ∀ D : Divisor K F, Divisor.degree D = (g : ℤ) - 1 → 0 < ell D → 0 < ell (D + ξ)) :
    ξ ∈ Divisor.principal (K := K) (F := F) := by
  classical
  rcases isEmpty_or_nonempty (Place K F) with empty | nonempty
  · rw [show ξ = 0 from Finsupp.ext fun v => empty.elim v]
    exact zero_mem _
  obtain ⟨P⟩ := nonempty
  apply principal_of_section hξ
  by_contra! noSections
  have residual := hRR ξ
  rw [hξ] at residual
  have : Infinite (Place K F) := IsCurveOver.infinite_places P
  obtain ⟨T, -, count, vanish⟩ :=
    RROpens.exists_finset_subset_ell_sub_sum_single_eq_zero Kc g hRR
      (Kc - ξ) Set.univ Set.infinite_univ
  let E : Divisor K F := ∑ v ∈ T, Finsupp.single v 1
  have eff : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one
  have deg : E.degree = (g : ℤ) - 1 := by
    have size : E.degree = T.card :=
      RROpens.degree_points T (fun v _ => IsCurveOver.deg_eq_one_of_isAlgClosed v)
    omega
  have positive : 0 < ell E := by
    have larger := hRR (E + Finsupp.single P 1)
    rw [map_add, deg, degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed P,
      Nat.cast_one, mul_one] at larger
    have : Module.Finite K (LSpace (E + Finsupp.single P 1)) :=
      Module.finite_of_finrank_pos (show 0 < ell (E + Finsupp.single P 1) by omega)
    have inc : E ≤ E + Finsupp.single P 1 := le_add_of_nonneg_right
      (Finsupp.single_nonneg.mpr zero_le_one)
    have : Module.Finite K (LSpace E) := Submodule.finiteDimensional_of_le (lSpace_mono inc)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨1, lSpace_mono eff one_mem_lSpace_zero⟩, fun e => one_ne_zero (congrArg Subtype.val e)⟩
  have translated := h E deg positive
  have rr := hRR (E + ξ)
  change ell (Kc - ξ - E) = 0 at vanish
  rw [show Kc - (E + ξ) = Kc - ξ - E by abel, vanish, map_add, deg, hξ] at rr
  omega

end AlgebraicCurve.Divisor
