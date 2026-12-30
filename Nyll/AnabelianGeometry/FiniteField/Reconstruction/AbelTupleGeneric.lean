/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelFreeCoordinates
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTupleFilter

/-! # Iterated general choices of scalars and nonempty Zariski opens -/

public section

namespace AlgebraicCurve.Constructible

open Filter MvPolynomial

variable {K I J A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Transfer nonvanishing along a substitution given by regular functions. -/
theorem Generic.nonzero_tuple {x : J → A →ₐ[K] K} {l : Filter J}
    (hx : Generic x l) (u : I → A) (v : J → I → K) (he : ∀ j i, x j (u i) = v j i)
    (a : MvPolynomial I K) (j : J) (h : tuple K I (v j) a ≠ 0) :
    ∀ᶠ k in l, tuple K I (v k) a ≠ 0 := by
  have eq (k : J) : x k (aeval u a) = tuple K I (v k) a := by
    have hmap : (x k).comp (aeval u) = tuple K I (v k) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, aeval_X, tuple_X, he]
    exact DFunLike.congr_fun hmap a
  exact (hx _ j ((eq j).trans_ne h)).mono fun k hk => (eq k).symm.trans_ne hk

theorem fin_tuple_generic (K : Type*) [Field K] (n : ℕ) :
    Generic (tuple K (Fin n)) (tupleCofinite n) := by
  induction n with
  | zero =>
    intro a x hx
    rw [eventually_tuple_zero, ← Subsingleton.elim x (Fin.elim0 : Fin 0 → K)]
    exact hx
  | succ n ih =>
    intro a x hx
    rw [eventually_tuple_succ]
    have h : ∀ᶠ t in cofinite, tuple K (Fin (n + 1)) (Fin.cons t (Fin.tail x)) a ≠ 0 := by
      refine (line_generic K).nonzero_tuple (Fin.cons Polynomial.X
        (fun i => Polynomial.C (x i.succ))) (fun t => Fin.cons t (Fin.tail x)) ?_ a (x 0) ?_
      · intro t i
        cases i using Fin.cases with
        | zero =>
          simp only [line, Fin.cons_zero, Polynomial.aeval_X]
        | succ i =>
          simp only [line, Fin.cons_succ, Polynomial.aeval_C, Algebra.algebraMap_self_apply,
            Fin.tail_def]
      · rwa [Fin.cons_self_tail]
    refine h.mono fun t ht => ih.nonzero_tuple (Fin.cons (C t) X)
      (fun u => Fin.cons t u) ?_ a (Fin.tail x) ht
    intro u i
    cases i using Fin.cases with
    | zero =>
      simp only [tuple, Fin.cons_zero, aeval_C, Algebra.algebraMap_self_apply]
    | succ i =>
      simp only [Fin.cons_succ, tuple_X]

theorem Family.general_iff_tuple {n : ℕ} [Infinite K] (e : I ≃ Fin n)
    {p : (I → K) → Prop} (h : Family (tuple K I) p) :
    (∀ᶠ x in general K I, p x) ↔ ∀ᶠ t in tupleCofinite n, p (fun i => t (e i)) := by
  let v : (Fin n → K) → I → K := fun t i => t (e i)
  have hg : Generic (tuple K I) (map v (tupleCofinite n)) := by
    intro a x hx
    rw [eventually_map]
    refine (fin_tuple_generic K n).nonzero_tuple (fun i => X (e i)) v
      (fun t i => tuple_X t (e i)) a (fun i => x (e.symm i)) ?_
    have he : v (fun i => x (e.symm i)) = x := by
      funext i
      exact congrArg x (e.symm_apply_apply i)
    rwa [he]
  obtain ⟨b, hb⟩ := h.generic_value
  exact ((eventually_congr (hb _ (tuple_generic K I))).trans eventually_const).trans
    ((eventually_congr (hb _ hg)).trans eventually_const).symm

end AlgebraicCurve.Constructible
