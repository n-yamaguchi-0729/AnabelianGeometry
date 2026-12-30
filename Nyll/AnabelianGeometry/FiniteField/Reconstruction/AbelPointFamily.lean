/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelChartValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelScalarCoordinates

/-! # Moving points over a family of characters -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Filter Divisor LSpace

variable {K F I A J B : Type*} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K}

/-- A varying place, tested by rational functions and individual point conditions. -/
structure PointFamily (x : I → A →ₐ[K] K) (P : I → Place K F) : Prop where
  /-- Every fixed rational function has a piecewise rational value. -/
  eval (f : F) : Scalar x (fun i => (P i).evalAt f)
  /-- Every fiber over a fixed place is constructible. -/
  fiber (R : Place K F) : Family x (fun i => P i = R)

namespace PointFamily

variable {P Q : I → Place K F}

theorem const (x : I → A →ₐ[K] K) (R : Place K F) : PointFamily x (fun _ => R) :=
  ⟨fun f => Scalar.const x (R.evalAt f), fun Q => Family.const x (R = Q)⟩

theorem subst (h : PointFamily x P) {u : J → I} (hu : Coordinates y x u) :
    PointFamily y (fun j => P (u j)) :=
  ⟨fun f => (h.eval f).subst hu, fun R => (h.fiber R).subst hu⟩

theorem finite (h : PointFamily x P) {s : Set (Place K F)} (hs : s.Finite) :
    Family x (fun i => P i ∈ s) := by
  classical
  refine (Family.some_finset hs.toFinset (fun R _ => h.fiber R)).congr ?_
  intro i
  constructor
  · rintro ⟨R, hR, he⟩
    exact he.symm ▸ hs.mem_toFinset.mp hR
  · exact fun hi => ⟨P i, hs.mem_toFinset.mpr hi, rfl⟩

theorem patch (h : PointFamily x P) {f g : Place K F → K} (s : Finset (Place K F))
    (hf : Scalar x (fun i => f (P i))) (he : ∀ R ∉ s, f R = g R) :
    Scalar x (fun i => g (P i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact hf.congr fun i => he _ (Finset.notMem_empty _)
  | insert R s _ ih =>
    let u := fun T => if T = R then g R else f T
    have hu : Scalar x (fun i => u (P i)) :=
      Scalar.branch (h.fiber R) (Scalar.const x (g R)) hf
        (fun _ hi => ite_eq_left hi) (fun _ hi => ite_eq_right hi)
    refine ih hu ?_
    intro T ht
    unfold u
    by_cases hT : T = R
    · rw [ite_eq_left hT, hT]
    · rw [ite_eq_right hT]
      exact he T (fun hm => (Finset.mem_insert.mp hm).elim hT ht)

variable [IsAlgClosed K] [IsCurveOver K F]

theorem evalAtPoint (h : PointFamily x P) {D : Divisor K F} (f : LSpace D) :
    Scalar x (fun i => LSpace.evalAtPoint D (P i) f) := by
  exact h.patch (f := fun R => R.evalAt f.val) (g := fun R => LSpace.evalAtPoint D R f)
    D.support (h.eval f.val) fun _ hr => (eval_eq_evalAt (Finsupp.notMem_support_iff.mp hr) f).symm

omit [IsAlgClosed K] in
theorem on_chart (h : PointFamily x P) (S : Finset F) :
    Family x (fun i => P i ∈ chart K S) :=
  (h.finite (eventually_cofinite.mp (eventually_chart K S))).compl.congr fun _ => not_not

end PointFamily

variable [IsAlgClosed K] [IsCurveOver K F] {S : Finset F}

theorem IsChart.point_family (h : IsChart K S) :
    PointFamily (character K S) (fun P => P.val) := by
  refine ⟨h.scalar_evalAt, ?_⟩
  intro R
  by_cases hr : R ∈ chart K S
  · exact (Family.point h.bijective.injective ⟨R, hr⟩).congr fun _ =>
      ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
  · exact (Family.const _ False).congr fun P => iff_of_false id
      (fun he => hr (he ▸ P.property))

end AlgebraicCurve.Constructible
