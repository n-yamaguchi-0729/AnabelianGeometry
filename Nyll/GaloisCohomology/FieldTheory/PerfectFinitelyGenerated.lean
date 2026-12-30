/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Unramified.Finite

/-!
# Perfect finitely generated fields of positive characteristic are finite

A perfect field has zero differentials in positive characteristic. Over its prime subfield,
finite generation and the existing unramified finiteness criterion therefore make the
extension finite.
-/

@[expose] public section

namespace FieldTheory

/-- A perfect finitely generated field of positive prime characteristic is finite. -/
theorem finite_of_perfect_fg_charP
    (K : Type*) [Field K] [PerfectField K] [Field.FG K]
    (p : ℕ) [Fact p.Prime] [CharP K p] : Finite K := by
  let F := (⊥ : Subfield K)
  have : Algebra.EssFiniteType F K := Field.fg_iff_essFiniteType.mp inferInstance
  let D := KaehlerDifferential.D F K
  have hD (x : K) : D x = 0 := by
    obtain ⟨y, rfl⟩ := surjective_frobenius K p x
    rw [frobenius_def, D.leibniz_pow, ← Nat.cast_smul_eq_nsmul K,
      CharP.cast_eq_zero, zero_smul]
  have : Subsingleton (KaehlerDifferential F K) := by
    refine subsingleton_of_forall_eq 0 fun ω => ?_
    have hω : ω ∈ Submodule.span K (Set.range D) := by
      rw [show D = KaehlerDifferential.D F K from rfl,
        KaehlerDifferential.span_range_derivation]
      trivial
    have hz : Submodule.span K (Set.range D) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      exact (Submodule.mem_bot K).mpr (hD x)
    exact (Submodule.mem_bot K).mp (hz hω)
  have : Algebra.FormallyUnramified F K := ⟨inferInstance⟩
  have : Module.Finite F K := Algebra.FormallyUnramified.finite_of_free F K
  let : Fintype F := Subfield.fintypeBot K p
  exact Finite.of_injective (Module.finBasis F K).equivFun
    (Module.finBasis F K).equivFun.injective

end FieldTheory
