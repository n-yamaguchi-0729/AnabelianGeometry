/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCriticalTuple

/-! # Finite ordered presentations in a fixed theta fibre -/

@[expose] public section

namespace AlgebraicCurve.Divisor

open ThetaCycle

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
  [IsAlgClosed K] {A B W : Divisor K F} {m : ℕ}

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)
local notation "cl" => (QuotientAddGroup.mk' (principal (K := K) (F := F)))

omit [IsCurveOver K F] [IsAlgClosed K] in
theorem thetaFiber_eq_of_principal {A' B' : Divisor K F}
    (hA : IsPrincipal (A - A')) (hB : IsPrincipal (B - B')) :
    thetaFiber A B = thetaFiber A' B' := by
  ext ⟨P, Q⟩
  have he : ell (A - pt[P] - pt[Q]) = ell (A' - pt[P] - pt[Q]) := by
    apply ell_eq_of_isPrincipal_sub
    rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  have hf : ell (B - pt[P] + pt[Q]) = ell (B' - pt[P] + pt[Q]) := by
    apply ell_eq_of_isPrincipal_sub
    rwa [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
  simp only [thetaFiber, Set.mem_ofPred_eq, he, hf]

namespace CriticalTuple

/-- Ordered presentations above a pair of divisor classes, including the finite-fibre test. -/
def overClasses (W A B : Divisor K F) (t : Fin (m + m + 1) → Place K F) (Q : Place K F) :
    Prop :=
  CriticalData W (first t) (second t) (mark t) Q ∧ (thetaFiber A B).Finite ∧
    IsPrincipal (first t + pt[mark t] + pt[Q] - A) ∧
    IsPrincipal (second t + pt[mark t] - pt[Q] - B)

private theorem finite_two_classes (R : Place K F) (A B : Divisor K F) (P : Place K F) :
    {t : Fin (m + m + 1) → Place K F | mark t = P ∧
      ell (first t) = 1 ∧ cl (first t) = cl A ∧ ell (second t) = 1 ∧
        cl (second t) = cl B}.Finite := by
  have hs := (finite_tuple_class_fiber (Fin m) R (cl A)).prod
    (finite_tuple_class_fiber (Fin m) R (cl B))
  refine (hs.image fun z => pack z.1 z.2 P).subset ?_
  rintro t ⟨hp, ha, hA, hb, hB⟩
  exact ⟨(left t, right t), ⟨⟨ha, hA⟩, hb, hB⟩, by rw [← hp]; exact pack_self t⟩

omit [IsCurveOver K F] [IsAlgClosed K] in
private theorem class_eq_of_sub {D E : Divisor K F} (h : IsPrincipal (D - E)) :
    cl D = cl E := by
  rw [← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (mem_principal.mpr h)

/-- For fixed output classes with finite support, both representatives and their
orderings range over finite sets. -/
theorem finite_overClasses (R : Place K F) (W A B : Divisor K F) (m : ℕ) :
    {t : Fin (m + m + 1) → Place K F | ∃ Q, overClasses W A B t Q}.Finite := by
  by_cases hf : (thetaFiber A B).Finite
  · let s (z : Place K F × Place K F) :=
      {t : Fin (m + m + 1) → Place K F | mark t = z.1 ∧ ell (first t) = 1 ∧
        cl (first t) = cl (A - pt[z.1] - pt[z.2]) ∧ ell (second t) = 1 ∧
        cl (second t) = cl (B - pt[z.1] + pt[z.2])}
    have hs : ∀ z ∈ thetaFiber A B, (s z).Finite :=
      fun z _ => finite_two_classes R _ _ z.1
    refine (hf.biUnion hs).subset ?_
    rintro t ⟨Q, h, _, ha, hb⟩
    refine Set.mem_biUnion (x := (mark t, Q)) ?_ ?_
    · rw [← thetaFiber_eq_of_principal ha hb]
      exact h.mem_thetaFiber
    · obtain ⟨_, _, hx, hy, _⟩ := h
      refine ⟨rfl, hx.2, class_eq_of_sub ?_, hy.2, class_eq_of_sub ?_⟩
      · convert ha using 1
        abel
      · convert hb using 1
        abel
  · exact Set.finite_empty.subset fun _ ⟨_, _, he, _⟩ => (hf he).elim

end CriticalTuple

end AlgebraicCurve.Divisor
