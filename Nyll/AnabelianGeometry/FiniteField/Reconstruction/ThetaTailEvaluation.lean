/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaReducedTuple
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThetaIntersection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Canonical evaluations on the tail of an ordered Abel row -/

@[expose] public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open LSpace

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] {k : ℕ} {W D : Divisor K F} {t : Fin k → Place K F}

/-- Evaluation of canonical sections at the ordered theta points. -/
noncomputable def tailEvaluation (W : Divisor K F) (t : Fin k → Place K F) :
    LSpace W →ₗ[K] (Fin k → K) :=
  LinearMap.pi fun i => evalAtPoint W (t i)

/-- Independent point conditions imply distinctness even without an assumption
on the dimension of the linear system. -/
theorem injective_of_tailEvaluation_surjective (h : Function.Surjective (tailEvaluation W t)) :
    Function.Injective t := by
  intro i j he
  by_contra hne
  obtain ⟨α, hα⟩ := h (Pi.single j 1)
  have h₁ : evalAtPoint W (t i) α = 0 :=
    (congrFun hα i).trans (Pi.single_eq_of_ne hne _)
  have h₂ : evalAtPoint W (t j) α = 1 :=
    (congrFun hα j).trans (Pi.single_eq_same _ _)
  rw [he, h₂] at h₁
  exact one_ne_zero h₁

/-- At distinct points the kernel consists of sections vanishing on the whole divisor. -/
theorem tailEvaluation_eq_zero_iff (hi : Function.Injective t) (α : LSpace W) :
    tailEvaluation W t α = 0 ↔ α.val ∈ LSpace (W - tupleDivisor t) := by
  constructor
  · intro he
    by_cases hn : α.val = 0
    · rw [hn]
      exact Submodule.zero_mem _
    rw [← effective_divOf_add_iff hn, ← add_sub_assoc, sub_nonneg]
    intro P
    by_cases hp : P ∈ Set.range t
    · obtain ⟨i, rfl⟩ := hp
      rw [tupleDivisor_apply_of_injective hi]
      have hv := (evalAtPoint_zero_iff_pos (t i) hn).mp (congrFun he i)
      omega
    · rw [tupleDivisor_apply_of_notMem hp]
      exact (effective_divOf_add_iff hn).mpr α.property P
  · intro h
    funext i
    exact (evalAtPoint_zero_iff (t i) α).mpr
      (lSpace_mono (sub_le_sub_left (point_le_tupleDivisor t i) W) h)

/-- Rank of the kernel for a tuple without repetitions. -/
theorem finrank_ker_tailEvaluation (W : Divisor K F) (hi : Function.Injective t) :
    Module.finrank K (LinearMap.ker (tailEvaluation W t)) = ell (W - tupleDivisor t) := by
  have hmap : (LinearMap.ker (tailEvaluation W t)).map (LSpace W).subtype =
      LSpace (W - tupleDivisor t) := by
    apply le_antisymm
    · rintro _ ⟨α, h, rfl⟩
      exact (tailEvaluation_eq_zero_iff hi α).mp h
    · intro f hf
      have hm : f ∈ LSpace W := lSpace_mono (sub_le_self _ (tupleDivisor_nonneg t)) hf
      exact ⟨⟨f, hm⟩, (tailEvaluation_eq_zero_iff hi ⟨f, hm⟩).mpr hf, rfl⟩
  change _ = Module.finrank K (LSpace (W - tupleDivisor t))
  rw [← Submodule.finrank_map_subtype_eq (LSpace W), hmap]

variable [Algebra.EssFiniteType K F]

private theorem surjective_iff_ell_one (p : Place K F) (hw : IsCanonicalClass W)
    (hd : D.degree = (genusFF K F : ℤ) - 1)
    {u : Fin (genusFF K F - 1) → Place K F}
    (hu : tupleDivisor u ∈ completeLinearSystem D) (hi : Function.Injective u) :
    Function.Surjective (tailEvaluation W u) ↔ ell D = 1 := by
  have he := (degree_of_mem_completeLinearSystem hu).trans hd
  have h₀ := degree_nonneg_of_nonneg hu.1
  have hg : 1 ≤ genusFF K F := by omega
  have : FiniteDimensional K (LSpace W) :=
    Module.finite_of_finrank_pos (show 0 < ell W by rw [hw.2]; exact hg)
  have hr := (tailEvaluation W u).finrank_range_add_finrank_ker
  rw [finrank_ker_tailEvaluation W hi,
    show Module.finrank K (LSpace W) = genusFF K F from hw.2] at hr
  have hrr := hw.riemannRoch p (tupleDivisor u)
  rw [he, ell_eq_of_isPrincipal_sub hu.2] at hrr
  rw [← LinearMap.range_eq_top]
  constructor
  · intro ht
    rw [ht, finrank_top, Module.finrank_pi, Fintype.card_fin] at hr
    omega
  · intro ht
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    omega

/-- Evaluation on an ordered theta representative has full rank exactly
when the class is regular and its unique representative is reduced. -/
theorem tailEvaluation_surjective_iff (p : Place K F) (hw : IsCanonicalClass W)
    (hd : D.degree = (genusFF K F : ℤ) - 1)
    {u : Fin (genusFF K F - 1) → Place K F}
    (hu : tupleDivisor u ∈ completeLinearSystem D) :
    Function.Surjective (tailEvaluation W u) ↔ ReducedStar D := by
  constructor
  · intro h
    have hi := injective_of_tailEvaluation_surjective h
    have hx : IsThetaStar D := ⟨hd, (surjective_iff_ell_one p hw hd hu hi).mp h⟩
    exact (reducedStar_iff_injective hx hu).mpr hi
  · intro hx
    have hi := (reducedStar_iff_injective hx.1 hu).mp hx
    exact (surjective_iff_ell_one p hw hd hu hi).mpr hx.1.2

end AlgebraicCurve.Divisor.ThetaCycle
