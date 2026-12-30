/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelRiemannRoch
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Finite

/-! # Imposing independent conditions on both sides of a point correspondence -/

public section

namespace AlgebraicCurve.Divisor

open Filter

variable {K F L α I : Type*} [Field K] [IsAlgClosed K]
  [Field F] [Algebra K F] [IsCurveOver K F]

/-- An effective representative missing a point witnesses a strict dimension drop. -/
theorem ell_sub_point_lt_of_avoids (p : Place K F) {D E : Divisor K F}
    (hE : E ∈ completeLinearSystem D) (hp : E p = 0) :
    ell (D - Finsupp.single p 1) < ell D := by
  have hpos := (ell_pos_iff_completeLinearSystem_nonempty p D).mpr ⟨E, hE⟩
  have : Module.Finite K (LSpace D) := Module.finite_of_finrank_pos hpos
  refine Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_not_ge (lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))) ?_)
  intro hle
  obtain ⟨f, hf, he⟩ := isPrincipal_iff_eq_divOf.mp hE.2
  have hmem : f ∈ LSpace D := by
    refine mem_lSpace_iff_ord.mpr (.inr ?_)
    intro v
    rw [← divOf_coeff (K := K), ← he, sub_apply]
    have hv : 0 ≤ E v := hE.1 v
    omega
  have h := (mem_lSpace_iff_ord.mp (hle hmem)).resolve_left hf p
  rw [← divOf_coeff (K := K), ← he, sub_apply, sub_apply, hp,
    Finsupp.single_eq_same] at h
  omega

/-- All but finitely many points cut the section space down by one if it is nonzero. -/
private theorem eventually_ell_sub_point_le (x : α → Place K F) (hx : Function.Injective x)
    (p : Place K F) (D : Divisor K F) (n : ℕ) (h : ell D ≤ n + 1) :
    ∀ᶠ t in cofinite, ell (D - Finsupp.single (x t) 1) ≤ n := by
  by_cases hpos : 0 < ell D
  · obtain ⟨E, hE⟩ := (ell_pos_iff_completeLinearSystem_nonempty p D).mp hpos
    refine (hx.tendsto_cofinite.eventually E.support.eventually_cofinite_notMem).mono ?_
    intro t ht
    have hlt := ell_sub_point_lt_of_avoids (x t) hE (Finsupp.notMem_support_iff.mp ht)
    omega
  · refine Eventually.of_forall fun t => ?_
    by_contra! hlt
    obtain ⟨E, he, he'⟩ :=
      (ell_pos_iff_completeLinearSystem_nonempty p _).mp (lt_of_le_of_lt (Nat.zero_le n) hlt)
    apply hpos
    refine (ell_pos_iff_completeLinearSystem_nonempty p _).mpr
      ⟨E + Finsupp.single (x t) 1, add_nonneg he (Finsupp.single_nonneg.mpr zero_le_one), ?_⟩
    rw [show E + Finsupp.single (x t) 1 - D = E - (D - Finsupp.single (x t) 1) by abel]
    exact he'

variable [Field L] [Algebra K L] [IsCurveOver K L] [Infinite α] [Finite I]

/-- For any two injections from the same infinite set, one tuple imposes
independent conditions simultaneously on the first curve and on a finite
family of systems on the second curve. No regularity of the correspondence
or point count over a field of definition is needed. -/
theorem exists_simultaneous_ell_sub_points_zero
    (x : α → Place K F) (y : α → Place K L)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (A : Divisor K F) (B : I → Divisor K L) (n : ℕ)
    (hA : ell A ≤ n) (hB : ∀ i, ell (B i) ≤ n) :
    ∃ t : Fin n → α, ell (A - ∑ j, Finsupp.single (x (t j)) 1) = 0 ∧
      ∀ i, ell (B i - ∑ j, Finsupp.single (y (t j)) 1) = 0 := by
  induction n generalizing A B with
  | zero =>
    refine ⟨Fin.elim0, ?_, fun i => ?_⟩
    · rw [Fin.sum_univ_zero, sub_zero]
      exact Nat.eq_zero_of_le_zero hA
    · rw [Fin.sum_univ_zero, sub_zero]
      exact Nat.eq_zero_of_le_zero (hB i)
  | succ n ih =>
    obtain ⟨a⟩ : Nonempty α := inferInstance
    have ha := eventually_ell_sub_point_le x hx (x a) A n hA
    have hb := eventually_all.mpr fun i => eventually_ell_sub_point_le y hy (y a) (B i) n (hB i)
    obtain ⟨u, hu, hu'⟩ := (ha.and hb).exists
    obtain ⟨t, ht, ht'⟩ := ih (A - Finsupp.single (x u) 1)
      (fun i => B i - Finsupp.single (y u) 1) hu hu'
    refine ⟨Fin.cons u t, ?_, fun i => ?_⟩
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← sub_sub] using ht
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← sub_sub] using ht' i

end AlgebraicCurve.Divisor
