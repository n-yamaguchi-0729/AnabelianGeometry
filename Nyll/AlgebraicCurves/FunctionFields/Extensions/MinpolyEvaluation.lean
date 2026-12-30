/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Tower

/-! # Specializing the minimal polynomial of a transcendental function -/

public section

universe u

open Polynomial

namespace AlgebraicCurve

variable {k : Type u} {E R : Type*} [Field k] [IsAlgClosed k] [Field E] [Field R]
    [Algebra k E] [Algebra k R] [Algebra E R] [IsScalarTower k E R]

/-- If a function is transcendental over the algebraically closed
constants, a polynomial annihilating it has a nonconstant specialization
at some constant input. No separability assumption is needed. -/
theorem exists_transcendental_eval {x : R} (hx : Transcendental k x)
    {p : E[X]} (hp : p ≠ 0) (he : aeval x p = 0) :
    ∃ c : k, Transcendental k (p.eval (algebraMap k E c)) := by
  classical
  by_contra h
  have hc (a : k) : ∃ b : k, algebraMap k E b = p.eval (algebraMap k E a) := by
    have ha : IsAlgebraic k (p.eval (algebraMap k E a)) :=
      not_transcendental_iff.mp (not_exists.mp h a)
    exact minpoly.mem_range_of_degree_eq_one k _ <|
      IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral)
  choose b hb using hc
  let s := Finset.range (p.natDegree + 1)
  let v := Infinite.natEmbedding k
  let q := Lagrange.interpolate s v (b ∘ v)
  have hq : q.map (algebraMap k E) = p := by
    apply eq_of_degrees_lt_of_eval_index_eq s
      (show Set.InjOn (fun i ↦ algebraMap k E (v i)) s from
        ((algebraMap k E).injective.comp v.injective).injOn)
    · exact lt_of_le_of_lt degree_map_le (Lagrange.degree_interpolate_lt _ v.injective.injOn)
    · rw [degree_eq_natDegree hp, show s.card = _ from Finset.card_range _]
      exact_mod_cast Nat.lt_succ_self _
    intro i hi
    unfold q
    rw [eval_map_apply, Lagrange.eval_interpolate_at_node _ v.injective.injOn hi]
    exact hb _
  apply hx
  refine ⟨q, fun h ↦ hp (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
  rwa [← hq, aeval_map_algebraMap] at he

end AlgebraicCurve
