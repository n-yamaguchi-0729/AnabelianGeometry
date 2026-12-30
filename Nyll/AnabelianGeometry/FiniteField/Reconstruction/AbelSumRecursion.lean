/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCorrespondenceSums
public import Mathlib.Algebra.BigOperators.Fin

/-! # Adding the first pair in a sum of a correspondence -/

public section

namespace AnabelianGeometry.FiniteField

variable {X Y A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- No summands give the origin in the product. -/
theorem correspondenceSum_zero (a : X → A) (b : Y → B) (R : X → Y → Prop)
    (x : A) (y : B) : correspondenceSum a b R 0 x y ↔ x = 0 ∧ y = 0 := by
  constructor
  · rintro ⟨u, v, -, rfl, rfl⟩
    exact ⟨Fin.sum_univ_zero _, Fin.sum_univ_zero _⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, Fin.sum_univ_zero _, Fin.sum_univ_zero _⟩

/-- The recursion retains distinct witnesses for every pair of the
correspondence, so it applies to multivalued correspondences. -/
theorem correspondenceSum_succ (a : X → A) (b : Y → B) (R : X → Y → Prop)
    (n : ℕ) (x : A) (y : B) :
    correspondenceSum a b R (n + 1) x y ↔ ∃ p q z w, R p q ∧
      correspondenceSum a b R n z w ∧ a p + z = x ∧ b q + w = y := by
  constructor
  · rintro ⟨u, v, h, rfl, rfl⟩
    exact ⟨u 0, v 0, _, _, h 0, ⟨fun i => u i.succ, fun i => v i.succ,
      fun i => h i.succ, rfl, rfl⟩, (Fin.sum_univ_succ (fun i => a (u i))).symm,
        (Fin.sum_univ_succ (fun i => b (v i))).symm⟩
  · rintro ⟨p, q, z, w, h, ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩
    refine ⟨Fin.cons p u, Fin.cons q v, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact h
      | succ j => simpa only [Fin.cons_succ] using huv j
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]

end AnabelianGeometry.FiniteField
