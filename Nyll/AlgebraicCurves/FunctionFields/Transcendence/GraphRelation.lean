/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Degree bounds for relations on polynomial graphs -/

public section

namespace AlgebraicCurve

open MvPolynomial

variable {k A : Type*} [Field k] [Field A] [Algebra k A] {d n : ℕ}

/-- A polynomial relation on a graph in which the first variable
is a power of the second plus a constant is divisible by the
defining equation, provided the other coordinates are independent. -/
theorem graph_relation_dvd {x : Fin (d + 1) → A} (hx : AlgebraicIndependent k x)
    (c : k) (f : MvPolynomial (Fin (d + 2)) k)
    (hf : aeval (Fin.cons (x 0 ^ n + algebraMap k A c) x) f = 0) :
    X (Fin.succ 0) ^ n + C c - X 0 ∣ f := by
  let y : Fin (d + 2) → MvPolynomial (Fin (d + 1)) k := Fin.cons (X 0 ^ n + C c) X
  have he : (fun i ↦ aeval x (y i)) = Fin.cons (x 0 ^ n + algebraMap k A c) x := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [y, Fin.cons_zero, map_add, map_pow, aeval_X, aeval_C]
    simp only [y, Fin.cons_succ, aeval_X]
  have hy : aeval y f = 0 := by
    apply hx.eq_zero_of_aeval_eq_zero
    rwa [comp_aeval_apply, he]
  let q : MvPolynomial (Fin (d + 2)) k := X (Fin.succ 0) ^ n + C c - X 0
  have hq (i : Fin (d + 2)) : q ∣ rename Fin.succ (y i) - X i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [y, q, Fin.cons_zero, map_add, map_pow, rename_X, rename_C, dvd_refl]
    simp only [y, Fin.cons_succ, rename_X, sub_self, dvd_zero]
  have hd := dvd_aeval_sub_of_forall_dvd_sub f
    (f := fun i ↦ rename Fin.succ (y i)) (g := X) hq
  rwa [← comp_aeval_apply, hy, map_zero, aeval_X_left_apply, zero_sub, dvd_neg] at hd

/-- In degree less than the exponent in the second variable, all
nonzero polynomials stay nonzero after the specialization. This
bound is independent of the constant and of the other degrees. -/
theorem aeval_graph_ne_zero {x : Fin (d + 1) → A} (hx : AlgebraicIndependent k x)
    (c : k) {f : MvPolynomial (Fin (d + 2)) k} (hf : f ≠ 0)
    (hn : f.degreeOf (Fin.succ 0) < n) :
    aeval (Fin.cons (x 0 ^ n + algebraMap k A c) x) f ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := graph_relation_dvd hx c f h
  let j : Fin (d + 2) := Fin.succ 0
  let q : MvPolynomial (Fin (d + 2)) k := X j ^ n + C c - X 0
  have hlow : degreeOf j (C c - X 0) < degreeOf j (X j ^ n : MvPolynomial (Fin (d + 2)) k) := by
    apply (degreeOf_sub_le ..).trans_lt
    rw [degreeOf_C, degreeOf_X_of_ne (show j ≠ 0 from Fin.succ_ne_zero _),
      max_self, degreeOf_X_self_pow]
    exact Nat.zero_lt_of_lt hn
  have hdeg : q.degreeOf j = n := by
    rw [show q = X j ^ n + (C c - X 0) from add_sub_assoc ..,
      degreeOf_add_eq_of_degreeOf_lt hlow, degreeOf_X_self_pow]
  have hp : q * g ≠ 0 := hg ▸ hf
  apply hn.not_ge
  change n ≤ degreeOf j f
  rw [show f = q * g from hg, degreeOf_mul_eq (left_ne_zero_of_mul hp)
    (right_ne_zero_of_mul hp), hdeg]
  exact Nat.le_add_right _ _

end AlgebraicCurve
