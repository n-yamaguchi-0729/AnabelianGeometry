/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTupleGeneric

/-! # General linear combinations and affine lines in free coordinates -/

public section

open Filter MvPolynomial

namespace AlgebraicCurve.Constructible

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A condition true for general coefficients remains true along a line of
any fixed direction through a general point, away from finitely many scalars. -/
theorem eventually_general_on_line {p : (I → K) → Prop}
    (h : ∀ᶠ x in general K I, p x) (v : I → K) :
    ∀ᶠ x in general K I, ∀ᶠ t : K in cofinite, p (x + t • v) := by
  obtain ⟨f, hn, hf⟩ := eventually_general_iff.mp h
  refine eventually_general_iff.mpr ⟨f, hn, fun x hx => ?_⟩
  have hi : ∀ᶠ t : K in cofinite, tuple K I (x + t • v) f ≠ 0 := by
    refine (line_generic K).nonzero_tuple
      (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i))
      (fun t => x + t • v) ?_ f 0 ?_
    · intro t i
      unfold line
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
    · rwa [zero_smul, add_zero]
  exact hi.mono fun _ ht => hf _ ht

/-- With respect to any finite basis a nonzero linear form is nonzero
on a general vector. -/
theorem eventually_general_linear_ne_zero [Finite I] (b : Module.Basis I K V)
    (L : V →ₗ[K] K) {a : V} (ha : L a ≠ 0) :
    ∀ᶠ x in general K I, L (b.equivFun.symm x) ≠ 0 := by
  let _ : Fintype I := Fintype.ofFinite I
  let f : MvPolynomial I K := ∑ i, X i * C (L (b i))
  have he (x : I → K) : tuple K I x f = L (b.equivFun.symm x) := by
    unfold f
    rw [map_sum, b.equivFun_symm_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, tuple_X, map_smul, smul_eq_mul]
    change x i * aeval x (C (L (b i))) = _
    rw [aeval_C, Algebra.algebraMap_self_apply]
  have h : tuple K I (b.equivFun a) f ≠ 0 := by
    rw [he, LinearEquiv.symm_apply_apply]
    exact ha
  exact (tuple_generic K I f _ h).mono fun x hx => (he x) ▸ hx

end AlgebraicCurve.Constructible
