/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDegreeOne
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelOpenSums
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionFrames
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaCellTuple
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaIntersection
import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Module.Submodule.Union

/-! # A boundary linear system in genus zero or one -/

public section

universe u

namespace AlgebraicCurve.Divisor

open LSpace ThetaCycle

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {r : ℕ} {P : Fin r → Place K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

private theorem move_off_tuple (i : Fin r) {B : Divisor K F}
    (hB : 2 * (genusFF K F : ℤ) ≤ B.degree) :
    ∃ D ∈ completeLinearSystem B, ∀ j, D (P j) = 0 := by
  have hu (j) : ∃ f : LSpace B, evalAtPoint B (P j) f ≠ 0 := by
    obtain ⟨f, hf⟩ := exists_unit_section hB (P j)
    exact ⟨f, hf.trans_ne one_ne_zero⟩
  obtain ⟨f, hf⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun j => evalAtPoint B (P j)) hu
  have hn := (effective_coeff_of_eval_ne_zero (hf i)).1
  refine ⟨divOf f.val + B, ⟨(effective_divOf_add_iff hn).mpr f.property, ?_⟩,
    fun j => (effective_coeff_of_eval_ne_zero (hf j)).2⟩
  rw [add_sub_cancel_right]
  exact mem_principal.mp (divOf_mem_principal hn)

/-- An effective divisor of degree at least twice the genus misses the
boundary after moving in its class. The class chosen here removes one
coefficient in genus one and none in genus zero. -/
theorem exists_low_genus_boundary_system (hg : genusFF K F ≤ 1)
    (hr : 3 ≤ r) (hi : Function.Injective P) (i : Fin r) :
    ∃ D : Divisor K F, 0 ≤ D ∧ (∀ j, D (P j) = 0) ∧ ell D + 1 = r ∧
      ell (D - tupleDivisor P) = 0 ∧
      ∀ j, 0 < ell (D - tupleDivisor P + pt[P j]) ↔ genusFF K F = 1 ∧ j = i := by
  let T := tupleDivisor P
  let B := if genusFF K F = 1 then T - pt[P i] else T - pt[P i] - pt[P i]
  have ht : T.degree = r := degree_sum_geometric_points P
  have hp (j) : degree pt[P j] = 1 := by
    rw [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  have hb : B.degree = r + (genusFF K F : ℤ) - 2 := by
    unfold B
    split
    · rw [map_sub, ht, hp]
      omega
    · rw [map_sub, map_sub, ht, hp]
      omega
  obtain ⟨D, hd, ha⟩ := move_off_tuple (P := P) (B := B) i (by omega)
  have hD := (degree_of_mem_completeLinearSystem hd).trans hb
  obtain ⟨C, hc⟩ := exists_canonicalDivisor_genusFF_riemannRoch K F
  have h := ell_of_canonical_formula hc D (by omega)
  have hz : degree (D - T) = (genusFF K F : ℤ) - 2 := by rw [map_sub, ht]; omega
  refine ⟨D, hd.1, ha, by omega, ell_eq_zero_of_degree_neg
    (show degree (D - T) < 0 by omega), fun j => ?_⟩
  have htj : degree (D - T + pt[P j]) = (genusFF K F : ℤ) - 1 := by
    rw [map_add, hp]
    omega
  by_cases h₁ : genusFF K F = 1
  · have he : ell (D - T + pt[P j]) = ell (pt[P j] - pt[P i]) := by
      apply ell_eq_of_isPrincipal_sub
      rw [show D - T + pt[P j] - (pt[P j] - pt[P i]) = D - B by
        simp only [B, h₁, ↓reduceIte]
        abel]
      exact hd.2
    rw [he, and_iff_right h₁]
    constructor
    · intro hpos
      apply hi
      apply eq_of_single_sub_single_principal_of_genus_pos (by omega)
      exact mem_principal.mp (principal_of_section (by rw [map_sub, hp, hp, sub_self]) hpos)
    · intro hji
      subst j
      rw [sub_self, ell_zero_eq_one_of_constantsAreBase
        (constantsAreBase_of_deg_eq_one (P i) (IsCurveOver.deg_eq_one_of_isAlgClosed _))]
      exact Nat.one_pos
  · rw [ell_eq_zero_of_degree_neg (show degree (D - T + pt[P j]) < 0 by omega)]
    exact iff_of_false (lt_irrefl _) fun h => h₁ h.1

end AlgebraicCurve.Divisor
