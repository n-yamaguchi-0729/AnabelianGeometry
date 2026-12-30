/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaRowDual
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Splitting the kernel test into tail rank and conormal equations -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}

private theorem split_row_vectors (L : S → V →ₗ[K] (Fin k → K))
    (B : S → (S → K) → Module.Dual K V) :
    (∀ v : S × Fin (k + 1) → K, (∀ s x,
      (∑ i : Fin k, v (s, i.succ) * L s x i) + B s (fun r => v (r, 0)) x = 0) → v = 0) ↔
    ∀ (b : S → K) (w : S → Fin k → K), (∀ s x,
      (∑ i, w s i * L s x i) + B s b x = 0) → b = 0 ∧ w = 0 := by
  constructor
  · intro h b w hw
    let v : S × Fin (k + 1) → K := fun c =>
      Fin.cons (α := fun _ => K) (b c.1) (w c.1) c.2
    have h₁ : (fun s => v (s, 0)) = b := funext fun _ => Fin.cons_zero _ _
    have h₂ (s : S) (i : Fin k) : v (s, i.succ) = w s i := Fin.cons_succ _ _ _
    have hv := h v (by
      intro s x
      simp only [h₁, h₂]
      exact hw s x)
    exact ⟨funext fun s => (congrFun h₁ s).symm.trans (congrFun hv (s, 0)),
      funext fun s => funext fun i => (h₂ s i).symm.trans (congrFun hv (s, i.succ))⟩
  · intro h v hv
    obtain ⟨hb, hw⟩ := h (fun s => v (s, 0)) (fun s i => v (s, i.succ)) hv
    funext c
    obtain ⟨s, a⟩ := c
    cases a using Fin.cases with
    | zero => exact congrFun hb s
    | succ i => exact congrFun (congrFun hw s) i

/-- A row consists of independent tail variables and a functional of the
distinguished variables. The latter need only be tested on the common
zeroes of the tail forms in that row. -/
theorem row_elimination_iff (L : S → V →ₗ[K] (Fin k → K))
    (B : S → (S → K) → Module.Dual K V) (hB : ∀ s, B s 0 = 0) :
    (∀ v : S × Fin (k + 1) → K, (∀ s x,
      (∑ i : Fin k, v (s, i.succ) * L s x i) + B s (fun r => v (r, 0)) x = 0) → v = 0) ↔
    (∀ s, Function.Surjective (L s)) ∧
      ∀ b : S → K, (∀ s x, L s x = 0 → B s b x = 0) → b = 0 := by
  classical
  rw [split_row_vectors]
  constructor
  · intro h
    constructor
    · intro s
      apply (independent_coordinates_iff (L s)).mp
      intro w hw
      have ht := (h 0 (Pi.single s w) (by
        intro r x
        rw [hB, LinearMap.zero_apply, add_zero]
        by_cases he : r = s
        · subst r
          rw [Pi.single_eq_same]
          exact hw x
        · simp only [Pi.single_eq_of_ne he, Pi.zero_apply, zero_mul,
            Finset.sum_const_zero])).2
      simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun ht s
    · intro b hb
      choose w hw using fun s => exists_coordinate_weights (L s) (B s b) (hb s)
      exact (h b w hw).1
  · rintro ⟨hl, h⟩ b w hw
    have hb : b = 0 := by
      apply h
      intro s x hx
      simpa only [hx, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] using hw s x
    refine ⟨hb, ?_⟩
    funext s
    apply (independent_coordinates_iff (L s)).mpr (hl s)
    intro x
    simpa only [hb, hB, LinearMap.zero_apply, add_zero] using hw s x

end AlgebraicCurve.Divisor.ThetaCycle
