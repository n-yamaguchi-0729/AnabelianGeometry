/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.ThetaClosedTranslate
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndexedCofinite

/-! # Avoiding theta for a general integral combination of places -/

public section

namespace AlgebraicCurve.Divisor.ThetaCycle

open Filter Constructible

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [IsCurveOver K F] [Algebra.EssFiniteType K F] {D : Divisor K F}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

/-- Separately moving the points preserves generic avoidance of theta. -/
theorem eventually_not_onTheta_tuple_sum (p : Place K F) {n : ℕ}
    (c : Fin n → ℤ) (t : Fin n → Place K F)
    (hn : ¬ OnTheta (D + ∑ i, c i • pt[t i])) :
    ∀ᶠ s in tupleCofinite n, ¬ OnTheta (D + ∑ i, c i • pt[s i]) := by
  induction n generalizing D with
  | zero =>
    rw [eventually_tuple_zero]
    simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hn
  | succ n ih =>
    rw [Fin.sum_univ_succ, add_comm (c 0 • _), ← add_assoc] at hn
    rw [eventually_tuple_succ]
    refine (eventually_not_onTheta_add_point p (c 0) hn).mono ?_
    intro Q hQ
    rw [add_right_comm] at hQ
    have htail := ih (D := D + c 0 • pt[Q]) (fun i => c i.succ)
      (fun i => t i.succ) hQ
    simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc] using htail

/-- Arbitrary finite sets of coefficients can be used, including zero
coefficients and negative multiples of the characteristic. -/
theorem eventually_not_onTheta_indexed_sum (p : Place K F) {S : Type*} [Fintype S]
    (c : S → ℤ) (t : S → Place K F) (hn : ¬ OnTheta (D + ∑ i, c i • pt[t i])) :
    ∀ᶠ s in indexedCofinite S, ¬ OnTheta (D + ∑ i, c i • pt[s i]) := by
  let e := Fintype.equivFin S
  have he (s : S → Place K F) :
      ∑ i, c (e.symm i) • pt[s (e.symm i)] = ∑ i, c i • pt[s i] :=
    e.symm.sum_comp fun i => c i • pt[s i]
  rw [← he] at hn
  have h := eventually_not_onTheta_tuple_sum p (D := D)
    (fun i => c (e.symm i)) (fun i => t (e.symm i)) hn
  rw [eventually_indexed_iff]
  refine h.mono fun s hs => ?_
  rw [← he]
  change ¬ OnTheta (D + ∑ i, c (e.symm i) • pt[s (e (e.symm i))])
  simp only [Equiv.apply_symm_apply]
  exact hs

end AlgebraicCurve.Divisor.ThetaCycle
