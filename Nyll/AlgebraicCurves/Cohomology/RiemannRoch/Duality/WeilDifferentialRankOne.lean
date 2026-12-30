/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus

/-! # Rank one of the space of Weil differentials

Reduce the second residue pairing modulo the image of the first. At a sufficiently
negative bound the quotient cannot contain another copy of the section space.
A nonzero element in the kernel then gives the required multiplier.
-/

public section

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.WeilDifferentialRankOne

open AlgebraicCurve Module

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem weilSmul_zero_left [HasPrincipalDivisors K F] (φ : Module.Dual K (adeleSpace K F)) :
    weilSmul K F (0 : F) φ = 0 := by
  refine LinearMap.ext fun a => ?_
  have vanish : adeleSpaceMul K F (0 : F) a = 0 :=
    Subtype.ext (funext fun v => zero_mul (a.val v))
  rw [weilSmul_apply, vanish, map_zero, LinearMap.zero_apply]

private theorem unique_multiplier [HasPrincipalDivisors K F]
    {φ : Module.Dual K (adeleSpace K F)} (nz : φ ≠ 0)
    {x y : F} (eq : weilSmul K F x φ = weilSmul K F y φ) : x = y := by
  by_contra ne
  apply nz
  apply weilSmul_injective (sub_ne_zero.mpr ne)
  rw [map_zero]
  refine LinearMap.ext fun a => ?_
  have sub : adeleSpaceMul K F (x - y) a = adeleSpaceMul K F x a - adeleSpaceMul K F y a :=
    Subtype.ext (funext fun v => sub_mul x y (a.val v))
  rw [weilSmul_apply, sub, map_sub, LinearMap.zero_apply]
  exact sub_eq_zero.mpr (LinearMap.congr_fun eq a)

private theorem overlap {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (a b : U →ₗ[K] V) (inj : Function.Injective a)
    (large : finrank K V < finrank K U + finrank K U) :
    ∃ y : U, y ≠ 0 ∧ ∃ x, a x = b y := by
  let q := (LinearMap.range a).mkQ.comp b
  have lost : ¬Function.Injective q := by
    intro injective
    have dim := Submodule.finrank_quotient_add_finrank (LinearMap.range a)
    rw [LinearMap.finrank_range_of_inj inj] at dim
    have := LinearMap.finrank_le_finrank_of_injective injective
    exact large.not_ge ((Nat.add_le_add_right this _).trans_eq dim)
  obtain ⟨x, y, eq, ne⟩ := Function.not_injective_iff.mp lost
  refine ⟨x - y, sub_ne_zero.mpr ne, ?_⟩
  change b (x - y) ∈ LinearMap.range a
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact (map_sub q x y).trans (sub_eq_zero.mpr eq)

section

variable [IsCurveOver K F] [Nonempty (Place K F)]

theorem rankOne_of_index {γ : ℤ}
    (index : ∀ D : Divisor K F,
      (indexOfSpecialty D : ℤ) = (ell D : ℤ) - (D.degree + 1 - γ)) :
    WeilDifferentialRankOne K F := by
  intro φ hφ nz μ hμ
  obtain ⟨A, first⟩ := mem_weilDifferentialModule_iff.mp hφ
  obtain ⟨B, second⟩ := mem_weilDifferentialModule_iff.mp hμ
  obtain ⟨W, leA, leB⟩ := omegaSpace_directed A B
  obtain ⟨P⟩ := (inferInstance : Nonempty (Place K F))
  let n : ℤ := max 0 (max (1 - γ) (3 * γ - 2 * W.degree)) + 1
  let D : Divisor K F := Finsupp.single P (-n)
  have small : D.degree ≤ -n := by
    have : Module.Finite K P.ResidueField := IsCurveOver.finiteResidue P
    have degree : 1 ≤ (P.deg : ℤ) := by exact_mod_cast (show 1 ≤ P.deg from finrank_pos)
    unfold D
    rw [Divisor.degree_single, neg_mul, neg_le_neg_iff]
    exact le_mul_of_one_le_right (by unfold n; omega) degree
  unfold n at small
  have atD := index D
  have atW := index (W - D)
  rw [map_sub] at atW
  rw [ell_eq_zero_of_degree_neg (show D.degree < 0 by omega)] at atD
  have rank := finrank_omegaSpace_eq_indexOfSpecialty D
  have : Module.Free K (omegaSpace D) := Module.Free.of_divisionRing K ↥(omegaSpace D)
  have : Module.Finite K (omegaSpace D) :=
    Module.finite_of_finrank_pos (R := K) (M := ↥(omegaSpace D))
    (show 0 < finrank K (omegaSpace D) by omega)
  have bound : finrank K (omegaSpace D) < ell (W - D) + ell (W - D) := by omega
  obtain ⟨y, hy, x, eq⟩ := overlap (K := K) (U := ↥(LSpace (W - D))) (V := ↥(omegaSpace D))
    (residuePairing K F W D (leA first))
    (residuePairing K F W D (leB second)) (residuePairing_injective W D (leA first) nz) bound
  have y0 : y.val ≠ 0 := fun e => hy (Subtype.ext e)
  have answer : μ = weilSmul K F (x.val / y.val) φ := by
    apply weilSmul_injective y0
    rw [← LinearMap.comp_apply, ← weilSmul_mul, div_mul_cancel₀ _ y0]
    exact congrArg Subtype.val eq.symm
  exact ⟨_, answer, fun z hz => unique_multiplier nz (hz.symm.trans answer)⟩

theorem weilDifferentialRankOne_of_genusReached
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) :
    WeilDifferentialRankOne K F :=
  rankOne_of_index (γ := γ) fun D => (indexOfSpecialty_eq_of_genusReached h D).2

end

theorem _root_.AlgebraicCurve.weilDifferentialRankOne_of_stichtenothGenusExists
    [IsCurveOver K F] (h : StichtenothGenusExists K F) : WeilDifferentialRankOne K F := by
  have : Nonempty (Place K F) := h.1
  obtain ⟨γ, formula⟩ := exists_genus_riemannIndex_of_stichtenothGenusExists h
  intro φ hφ nz μ hμ
  exact rankOne_of_index (γ := γ) (fun D => (formula D).2) hφ nz hμ

end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.WeilDifferentialRankOne
