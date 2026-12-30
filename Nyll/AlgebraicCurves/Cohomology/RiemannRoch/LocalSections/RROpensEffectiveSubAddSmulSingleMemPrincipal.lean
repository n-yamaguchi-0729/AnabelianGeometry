/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

/-! # Effective representatives after adding the genus at a degree-one place -/

@[expose] public section

universe u v

open AlgebraicCurve

theorem AlgebraicCurve.RROpens.exists_effective_sub_add_smul_single_mem_principal {K : Type
  u} {F : Type v} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] (g : ℕ) (Kc : Divisor K F)
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g)
    (P : Place K F) (hP : P.deg = 1) (A : Divisor K F) (hA : Divisor.degree A = 0) :
    ∃ E : Divisor K F, (∀ v, 0 ≤ E v) ∧
      E - (A + (g : ℤ) • Finsupp.single P 1) ∈ Divisor.principal (K := K) (F := F) := by
  let D : Divisor K F := A + (g : ℤ) • Finsupp.single P 1
  have hdegree : Divisor.degree D = g := by
    dsimp only [D]
    rw [map_add, map_zsmul, Divisor.degree_single, hA, hP]
    simp only [Nat.cast_one, mul_one, smul_eq_mul, zero_add]
  have : Nontrivial (LSpace D) := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    have h := hRR D
    rw [hdegree] at h
    change 0 < ell D
    omega
  obtain ⟨f, hf⟩ := exists_ne (0 : LSpace D)
  have hf0 : (f : F) ≠ 0 := fun he => hf (Subtype.ext he)
  obtain ⟨P_f, hP_f, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) (f : F) hf0
  have hE (v : Place K F) : 0 ≤ (D + P_f) v := by
    have hv := (mem_lSpace_iff_ord.mp f.property).resolve_left hf0 v
    rw [add_apply, hP_f v]
    omega
  refine ⟨D + P_f, hE, ?_⟩
  change D + P_f - D ∈ Divisor.principal (K := K) (F := F)
  rw [add_sub_cancel_left]
  exact ⟨f, hf0, hP_f⟩
