/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # Coordinate independence under linear disjointness -/

public section

namespace IntermediateField.LinearDisjoint

open MvPolynomial

variable {k X ι : Type*} [Field k] [Field X] [Algebra k X] {A C : IntermediateField k X}

/-- Linear disjointness preserves algebraic independence of any
family in the second field when the first is taken as coefficients. -/
theorem algebraicIndependent_right (h : A.LinearDisjoint C) {z : ι → C}
    (hz : AlgebraicIndependent k z) : AlgebraicIndependent A (C.val ∘ z) := by
  let b := basisMonomials ι k
  let f := (aeval (R := k) z).toLinearMap
  have hf : LinearIndependent k (f ∘ b) :=
    b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hz)
  have hl := h.linearIndependent_right hf
  let d := basisMonomials ι A
  let g := (aeval (R := A) (C.val ∘ z)).toLinearMap
  have he : d.constr A (C.val ∘ (f ∘ b)) = g := by
    apply d.constr_eq
    intro m
    change C.val (aeval z (basisMonomials ι k m)) =
      aeval (C.val ∘ z) (basisMonomials ι A m)
    rw [coe_basisMonomials, coe_basisMonomials, aeval_monomial, aeval_monomial, map_one, map_one,
      one_mul, one_mul, Finsupp.prod, Finsupp.prod, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ map_pow _ _ _
  have hi : Function.Injective (d.constr A (C.val ∘ (f ∘ b))) :=
    d.injective_constr_of_linearIndependent hl
  rw [he] at hi
  exact hi

end IntermediateField.LinearDisjoint
