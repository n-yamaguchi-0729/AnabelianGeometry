/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaTailEvaluation
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Boundary hyperplanes obtained from complete linear systems -/

@[expose] public section

universe u

namespace AlgebraicCurve.Divisor

open LSpace ThetaCycle

variable {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] {r : ℕ} {P : Fin r → Place K F} {D : Divisor K F}
  {l : (Fin r → K) →ₗ[K] K}

/-- An equation of the image of evaluation at the marked points. -/
def BoundaryForm (P : Fin r → Place K F) (D : Divisor K F)
    (l : (Fin r → K) →ₗ[K] K) : Prop :=
  ∀ x, l x = 0 ↔ ∃ f : LSpace D, ∀ i, evalAtPoint D (P i) f = x i

/-- Evaluation defines a hyperplane if its kernel vanishes and its
domain has the expected dimension. -/
theorem exists_boundaryForm (hr : 2 ≤ r) (hi : Function.Injective P)
    (hd : ell D + 1 = r) (hz : ell (D - tupleDivisor P) = 0) :
    ∃ l, BoundaryForm P D l := by
  have : FiniteDimensional K (LSpace D) :=
    Module.finite_of_finrank_pos (show 0 < ell D by omega)
  let V := LinearMap.range (tailEvaluation D P)
  have hv : Module.finrank K V + 1 = r := by
    have h := (tailEvaluation D P).finrank_range_add_finrank_ker
    rw [finrank_ker_tailEvaluation D hi, hz, add_zero] at h
    exact (congrArg (· + 1) h).trans hd
  have hV : V < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hv
    omega
  obtain ⟨l, hl, hle⟩ := V.exists_le_ker_of_lt_top hV
  have he : V = LinearMap.ker l := by
    by_contra hn
    have h₁ := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hn)
    have ht : LinearMap.ker l < ⊤ := lt_top_iff_ne_top.mpr (LinearMap.ker_eq_top.not.mpr hl)
    have h₂ := Submodule.finrank_lt_finrank_of_lt ht
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at h₂
    omega
  refine ⟨l, fun x => ?_⟩
  rw [← LinearMap.mem_ker, ← he]
  exact ⟨fun ⟨f, hf⟩ => ⟨f, congrFun hf⟩, fun ⟨f, hf⟩ => ⟨f, funext hf⟩⟩

/-- At points outside the support no local frame is needed. -/
theorem boundary_value {v : Place K F} (h : D v = 0) (f : LSpace D) :
    v.HasValue f.val (evalAtPoint D v f) := by
  have hv := evalAtPoint_value v f
  rwa [h, zpow_zero, one_mul] at hv

/-- For an effective divisor disjoint from the boundary, the constant
tuple belongs to the evaluation hyperplane. -/
theorem BoundaryForm.one (hl : BoundaryForm P D l) (hd : 0 ≤ D) (ha : ∀ i, D (P i) = 0) :
    l 1 = 0 := by
  let f : LSpace D := ⟨1, lSpace_mono hd one_mem_lSpace_zero⟩
  exact (hl _).mpr ⟨f, fun i => (boundary_value (ha i) f).unique (P i).hasValue_one⟩

end AlgebraicCurve.Divisor
