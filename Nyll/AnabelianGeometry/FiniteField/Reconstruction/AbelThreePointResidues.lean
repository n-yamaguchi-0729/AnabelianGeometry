/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCanonicalResidues

/-! # Compatibility of leading coefficients through an auxiliary third point -/

public section

namespace AlgebraicCurve.Divisor.IsCanonicalClass

open LSpace

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {W : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- Normalizations at an auxiliary point give compatible leading
coefficients for two different poles. The proof subtracts the normalized
section with poles Q and O to remove the pole at Q. -/
theorem three_point_relation (hw : IsCanonicalClass W) (O P Q : Place K F)
    (hp : P ≠ O) (hq : Q ≠ O) (hpq : P ≠ Q)
    (f : LSpace (W + pt[O] + pt[P])) (hf : evalAtPoint (W + pt[O] + pt[P]) P f = 1)
    (g : LSpace (W + pt[O] + pt[Q])) (hg : evalAtPoint (W + pt[O] + pt[Q]) Q g = 1)
    (s : LSpace (W + pt[P] + pt[Q])) :
    evalAtPoint (W + pt[P] + pt[Q]) P s * evalAtPoint (W + pt[O] + pt[P]) O f +
      evalAtPoint (W + pt[P] + pt[Q]) Q s * evalAtPoint (W + pt[O] + pt[Q]) O g = 0 := by
  let U := W + pt[O] + pt[P]
  let V := W + pt[O] + pt[Q]
  let T := W + pt[P] + pt[Q]
  let D := U + pt[Q]
  have hT : D - pt[O] = T := by unfold D T U; abel
  have hV : D - pt[P] = V := by unfold D V U; abel
  have hU : D - pt[Q] = U := add_sub_cancel_right _ _
  have hle (v : Place K F) : D - pt[v] ≤ D :=
    sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)
  let s' : LSpace D := ⟨s.val, lSpace_mono (hT ▸ hle O : T ≤ D) s.property⟩
  let g' : LSpace D := ⟨g.val, lSpace_mono (hV ▸ hle P : V ≤ D) g.property⟩
  have coeff {v w : Place K F} (h : v ≠ w) : D v = (D - pt[w]) v := by
    rw [sub_apply, Finsupp.single_eq_of_ne h, sub_zero]
  have hsP : evalAtPoint D P s' = evalAtPoint T P s :=
    evalAtPoint_eq_of_coeff (E := T) (by rw [← hT]; exact coeff hp) s'.property s.property rfl
  have hsQ : evalAtPoint D Q s' = evalAtPoint T Q s :=
    evalAtPoint_eq_of_coeff (E := T) (by rw [← hT]; exact coeff hq) s'.property s.property rfl
  have hsO : evalAtPoint D O s' = 0 := by
    rw [evalAtPoint_zero_iff, hT]
    exact s.property
  have hgP : evalAtPoint D P g' = 0 := by
    rw [evalAtPoint_zero_iff, hV]
    exact g.property
  have hgQ : evalAtPoint D Q g' = evalAtPoint V Q g :=
    evalAtPoint_eq_of_coeff (E := V) (by rw [← hV]; exact coeff hpq.symm)
      g'.property g.property rfl
  have hgO : evalAtPoint D O g' = evalAtPoint V O g :=
    evalAtPoint_eq_of_coeff (E := V) (by rw [← hV]; exact coeff hp.symm)
      g'.property g.property rfl
  let r := s' - evalAtPoint T Q s • g'
  have hr : r.val ∈ LSpace U := by
    rw [← hU, ← evalAtPoint_zero_iff]
    unfold r
    rw [map_sub, hsQ, map_smul, hgQ, hg, smul_eq_mul, mul_one, sub_self]
  let r' : LSpace U := ⟨r.val, hr⟩
  have hrP : evalAtPoint D P r = evalAtPoint U P r' :=
    evalAtPoint_eq_of_coeff (by rw [← hU]; exact coeff hpq) r.property r'.property rfl
  have hrO : evalAtPoint D O r = evalAtPoint U O r' :=
    evalAtPoint_eq_of_coeff (by rw [← hU]; exact coeff hq.symm) r.property r'.property rfl
  have h : evalAtPoint U O r' = evalAtPoint U P r' * evalAtPoint U O f :=
    hw.evalAtPoint_pair_relation O P f hf r'
  rw [← hrO, ← hrP] at h
  unfold r at h
  rw [map_sub, map_sub, hsO, hsP, map_smul, map_smul, hgO, hgP, smul_zero, sub_zero,
    smul_eq_mul, zero_sub] at h
  exact eq_neg_iff_add_eq_zero.mp h.symm

end AlgebraicCurve.Divisor.IsCanonicalClass
