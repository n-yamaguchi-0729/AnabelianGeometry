/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelScalarOperations

/-! # Finitely many exceptional values of a constructible scalar -/

public section

namespace AlgebraicCurve.Constructible.Scalar

open Filter

variable {K A I : Type*} [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {x : I → A →ₐ[K] K} {f g : I → K}

theorem patch_finset (hx : Function.Injective x) (s : Finset I) (hf : Scalar x f)
    (he : ∀ i ∉ s, f i = g i) : Scalar x g := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact hf.congr fun i => he i (Finset.notMem_empty i)
  | insert i s _ ih =>
    let h := fun j => if j = i then g i else f j
    have hh : Scalar x h :=
      branch (Family.point hx i) (const x (g i)) hf
        (fun _ hi => ite_eq_left hi) (fun _ hi => ite_eq_right hi)
    refine ih hh ?_
    intro j hj
    unfold h
    by_cases hji : j = i
    · rw [ite_eq_left hji, hji]
    · rw [ite_eq_right hji]
      exact he j (fun hmem => (Finset.mem_insert.mp hmem).elim hji hj)

theorem of_eventuallyEq (hx : Function.Injective x) (hf : Scalar x f)
    (he : ∀ᶠ i in cofinite, f i = g i) : Scalar x g := by
  classical
  have h := eventually_cofinite.mp he
  refine patch_finset hx h.toFinset hf ?_
  intro i hi
  by_contra hn
  exact hi (h.mem_toFinset.mpr hn)

end AlgebraicCurve.Constructible.Scalar
