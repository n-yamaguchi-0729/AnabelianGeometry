/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionEvaluation

/-! # The reduced divisor on a finite set of simple poles -/

@[expose] public section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {s : Finset (Place K F)} {P : Place K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- A divisor with one allowed simple pole at each member of a finite set. -/
noncomputable def simpleBound (s : Finset (Place K F)) : Divisor K F :=
  ∑ P ∈ s, pt[P]

theorem simpleBound_empty : simpleBound (∅ : Finset (Place K F)) = 0 := Finset.sum_empty

theorem simpleBound_insert [DecidableEq (Place K F)] (hp : P ∉ s) :
    simpleBound (insert P s) = simpleBound s + pt[P] := by
  unfold simpleBound
  rw [Finset.sum_insert hp, add_comm]

theorem simpleBound_nonneg (s : Finset (Place K F)) : 0 ≤ simpleBound s :=
  Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one

theorem simpleBound_one (hp : P ∈ s) : simpleBound s P = 1 := by
  unfold simpleBound
  rw [sum_apply, Finset.sum_eq_single_of_mem P hp, Finsupp.single_eq_same]
  exact fun Q _ h => Finsupp.single_eq_of_ne h.symm

theorem simpleBound_zero (hp : P ∉ s) : simpleBound s P = 0 := by
  unfold simpleBound
  rw [sum_apply]
  exact Finset.sum_eq_zero fun Q hQ => Finsupp.single_eq_of_ne (fun e => hp (e.symm ▸ hQ))

theorem point_le_simpleBound (hp : P ∈ s) : pt[P] ≤ simpleBound s :=
  Finset.single_le_sum (f := fun Q => pt[Q])
    (fun _ _ => Finsupp.single_nonneg.mpr zero_le_one) hp

end AlgebraicCurve.Divisor
