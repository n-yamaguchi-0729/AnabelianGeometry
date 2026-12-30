/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelThreePointResidues

/-! # Simultaneous normalization of the two-point relation -/

public section

namespace AlgebraicCurve.Divisor.IsCanonicalClass

open LSpace

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- For any numerically canonical divisor there are nonzero scalars,
one at each place, giving the two-pole residue identity on every pair
of distinct places. No choice of differential is needed. -/
theorem exists_residue_weights (hw : IsCanonicalClass W) (O : Place K F) :
    ∃ r : Place K F → K, (∀ v, r v ≠ 0) ∧
      ∀ P Q : Place K F, P ≠ Q → ∀ s : LSpace (W + pt[P] + pt[Q]),
        evalAtPoint (W + pt[P] + pt[Q]) P s * r P +
          evalAtPoint (W + pt[P] + pt[Q]) Q s * r Q = 0 := by
  classical
  choose f hf hf' using hw.exists_normalized_pair O
  let d (P : Place K F) := evalAtPoint (W + pt[O] + pt[P]) O (f P)
  let r (P : Place K F) := if P = O then 1 else -d P
  have hr : r O = 1 := ite_eq_left rfl
  have hr' (P : Place K F) (hp : P ≠ O) : r P = -d P := ite_eq_right hp
  refine ⟨r, ?_, ?_⟩
  · intro v
    by_cases hv : v = O
    · rw [hv, hr]
      exact one_ne_zero
    · rw [hr' v hv]
      exact neg_ne_zero.mpr (hf' v)
  · intro P Q hpq s
    by_cases hp : P = O
    · subst P
      have h := hw.evalAtPoint_pair_relation O Q (f Q) (hf Q) s
      rw [hr, hr' Q hpq.symm, mul_one, mul_neg, ← sub_eq_add_neg, sub_eq_zero]
      exact h
    by_cases hq : Q = O
    · subst Q
      have he : W + pt[P] + pt[O] = W + pt[O] + pt[P] := by abel
      let t : LSpace (W + pt[O] + pt[P]) := ⟨s.val, by rw [← he]; exact s.property⟩
      have h (v : Place K F) : evalAtPoint (W + pt[P] + pt[O]) v s =
          evalAtPoint (W + pt[O] + pt[P]) v t :=
        evalAtPoint_eq_of_coeff (congrArg (fun D : Divisor K F => D v) he)
          s.property t.property rfl
      rw [h P, h O, hr, hr' P hp, mul_one, mul_neg, add_comm, ← sub_eq_add_neg, sub_eq_zero]
      exact hw.evalAtPoint_pair_relation O P (f P) (hf P) t
    have h := hw.three_point_relation O P Q hp hq hpq (f P) (hf P) (f Q) (hf Q) s
    rw [hr' P hp, hr' Q hq, mul_neg, mul_neg, ← neg_add, neg_eq_zero]
    exact h

end AlgebraicCurve.Divisor.IsCanonicalClass
