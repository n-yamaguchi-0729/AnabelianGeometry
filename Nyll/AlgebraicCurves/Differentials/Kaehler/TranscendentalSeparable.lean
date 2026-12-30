/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import StacksFrontier.FieldTheory.KaehlerDifferential.CartierEquality

/-! # Separating coordinates from the Jacobi–Zariski sequence -/

@[expose] public section

namespace AlgebraicCurve

universe u v

open IntermediateField
open scoped TensorProduct

/-- A coordinate whose differential spans kills the relative differential module.
The pure tensors over the coordinate field already cover the middle term. -/
theorem unramified_over_coordinate {K : Type u} {F : Type v} [Field K] [Field F]
    [Algebra K F] (t : F)
    (span : ∀ ω : Ω[F⁄K], ∃ c : F, c • KaehlerDifferential.D K F t = ω) :
    Algebra.FormallyUnramified K⟮t⟯ F := by
  obtain ⟨_, _, _, _, exactAt, onto⟩ := jacobiZariski_exact_of_fieldExtensions K K⟮t⟯ F
  refine ⟨subsingleton_of_forall_eq 0 ?_⟩
  intro η
  obtain ⟨ω, rfl⟩ := onto η
  obtain ⟨c, hc⟩ := span ω
  apply (exactAt ω).mpr
  refine ⟨c ⊗ₜ[K⟮t⟯] KaehlerDifferential.D K K⟮t⟯ (AdjoinSimple.gen K t), ?_⟩
  rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D,
    AdjoinSimple.algebraMap_gen]
  exact hc

theorem exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
    {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
    [Algebra.Transcendental K F] (hΩ : Module.finrank F Ω[F⁄K] = 1) :
    ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F ∧ Algebra.IsSeparable K⟮t⟯ F := by
  have nonzero : ∃ t : F, KaehlerDifferential.D K F t ≠ 0 := by
    by_contra none
    have vanish : (⊤ : Submodule F Ω[F⁄K]) = ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
      rintro _ ⟨t, rfl⟩
      exact not_ne_iff.mp fun h => none ⟨t, h⟩
    have rank := congrArg (fun P : Submodule F Ω[F⁄K] => Module.finrank F P) vanish
    rw [finrank_top, finrank_bot, hΩ] at rank
    exact one_ne_zero rank
  obtain ⟨t, ht⟩ := nonzero
  have : Algebra.FormallyUnramified K⟮t⟯ F :=
    unramified_over_coordinate t ((finrank_eq_one_iff_of_ne_zero' _ ht).mp hΩ)
  have : Algebra.EssFiniteType K⟮t⟯ F := Algebra.EssFiniteType.of_comp K K⟮t⟯ F
  have finite : Module.Finite K⟮t⟯ F := Algebra.FormallyUnramified.finite_of_free K⟮t⟯ F
  refine ⟨t, ?_, finite, Algebra.FormallyUnramified.isSeparable K⟮t⟯ F⟩
  change ¬IsAlgebraic K t
  intro algebraic
  have : Algebra.IsAlgebraic K K⟮t⟯ := isAlgebraic_adjoin_simple algebraic.isIntegral
  have : Algebra.IsAlgebraic K⟮t⟯ F := Algebra.IsAlgebraic.of_finite K⟮t⟯ F
  exact Algebra.transcendental_iff_not_isAlgebraic.mp ‹Algebra.Transcendental K F›
    (Algebra.IsAlgebraic.trans (R := K) (S := K⟮t⟯) (A := F))

end AlgebraicCurve
