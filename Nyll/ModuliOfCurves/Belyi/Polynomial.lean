/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The finite branch condition for a polynomial

The source and target sets only record finite points. The missing point
at infinity maps to infinity for every nonconstant polynomial.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

variable {K : Type*} [Field K]

/-- A nonconstant polynomial sending the marked points and all finite
critical points into the specified set of values. -/
def MapsWithCriticalValues (p : K[X]) (s t : Set K) : Prop :=
  p.natDegree ≠ 0 ∧ ∀ x, x ∈ s ∨ p.derivative.eval x = 0 → p.eval x ∈ t

variable {p q : K[X]} {s t u : Set K}

theorem MapsWithCriticalValues.comp (hq : MapsWithCriticalValues q t u)
    (hp : MapsWithCriticalValues p s t) : MapsWithCriticalValues (q.comp p) s u := by
  refine ⟨by rw [natDegree_comp]; exact mul_ne_zero hq.1 hp.1, fun x hx => ?_⟩
  rw [eval_comp]
  apply hq.2
  rcases hx with h | h
  · exact .inl (hp.2 x (.inl h))
  rw [derivative_comp, eval_mul, eval_comp, mul_eq_zero] at h
  exact h.imp_left fun hx => hp.2 x (.inr hx)

theorem MapsWithCriticalValues.mono (hp : MapsWithCriticalValues p s t)
    (hs : u ⊆ s) : MapsWithCriticalValues p u t :=
  ⟨hp.1, fun x hx => hp.2 x (hx.imp_left fun h => hs h)⟩

/-- The polynomial defines a cover unramified away from zero, one and infinity. -/
def IsBelyiPolynomial (p : K[X]) : Prop :=
  MapsWithCriticalValues p ∅ {0, 1}

theorem IsBelyiPolynomial.critical (hp : IsBelyiPolynomial p) (x : K)
    (hx : p.derivative.eval x = 0) : p.eval x = 0 ∨ p.eval x = 1 :=
  hp.2 x (.inr hx)

/-- The critical values of a nonconstant polynomial form a finite set. -/
theorem finite_criticalValues [CharZero K] (hp : p.natDegree ≠ 0) :
    ((fun x => p.eval x) '' {x | p.derivative.eval x = 0}).Finite :=
  (finite_setOfPred_isRoot (derivative_ne_zero.mpr hp)).image _

end Nyll.ModuliOfCurves.Belyi
