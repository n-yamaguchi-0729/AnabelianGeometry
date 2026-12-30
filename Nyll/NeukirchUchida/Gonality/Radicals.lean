/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Gonality.Ramification

/-! # Families of independent quadratic radicals -/

@[expose] public section

namespace Nyll.NeukirchUchida.Gonality

open AlgebraicCurve IntermediateField IsLocalRing Horizontal

variable {ι k F M A : Type*} [Field k] [Field F] [Field M] [Field A]
    [Algebra k F] [Algebra F M]

/-- Square roots of distinct translates of the rational parameter, up to
individual nonzero factors in the coefficient field. -/
structure Radicals (k F M ι : Type*) [Field k] [Field F] [Field M]
    [Algebra k F] [Algebra F M] where
  /-- Rational parameter. -/
  s : F
  /-- Transcendence of the parameter. -/
  trans : Transcendental k s
  /-- The parameter generates the rational subfield. -/
  gen : k⟮s⟯ = ⊤
  /-- Branch values. -/
  a : ι → k
  /-- Distinctness of branch values. -/
  inj : Function.Injective a
  /-- Constant factors. -/
  c : ι → k
  /-- The factors do not vanish. -/
  ne : ∀ i, c i ≠ 0
  /-- The chosen square roots. -/
  y : ι → M
  /-- Defining equations. -/
  sq : ∀ i, y i ^ 2 = algebraMap F M (algebraMap k F (c i) * (s - algebraMap k F (a i)))

/-- A single sign change. -/
def Flips [Algebra F A] (y : ι → A) (i : ι) (g : Gal(A/F)) : Prop :=
  g (y i) = -y i ∧ ∀ j, j ≠ i → g (y j) = y j

namespace Radicals

variable (r : Radicals k F M ι)

/-- The parameter vanishing at the specified branch value. -/
noncomputable def parameter (i : ι) : M := algebraMap F M (r.s - algebraMap k F (r.a i))

theorem parameter_ne (i : ι) : r.parameter i ≠ 0 := by
  apply (map_ne_zero _).mpr
  apply sub_ne_zero.mpr
  intro he
  exact r.trans (he.symm ▸ isAlgebraic_algebraMap _)

theorem y_ne (i : ι) : r.y i ≠ 0 := by
  intro he
  have h := r.sq i
  rw [he, zero_pow (by decide : 2 ≠ 0), map_mul] at h
  exact mul_ne_zero ((map_ne_zero _).mpr ((map_ne_zero _).mpr (r.ne i))) (r.parameter_ne i) h.symm

variable [Algebra k M] [IsScalarTower k F M]

theorem ord_sq (w : Place k M) (i : ι) : 2 * w.ord (r.y i) = w.ord (r.parameter i) := by
  have h := congrArg w.ord (r.sq i)
  rw [_root_.sq, w.ord_mul (r.y_ne i) (r.y_ne i), map_mul, ← IsScalarTower.algebraMap_apply k F M,
    ← Algebra.smul_def, w.ord_smul_of_ne_zero (r.ne i)] at h
  exact (two_mul _).trans h

theorem ord_other {w : Place k M} {i : ι} (ht : 0 < w.ord (r.parameter i))
    {j : ι} (hne : j ≠ i) : w.ord (r.y j) = 0 := by
  have he : r.parameter j = algebraMap k M (r.a i - r.a j) + r.parameter i := by
    unfold parameter
    rw [IsScalarTower.algebraMap_apply k F M, ← map_add, map_sub (algebraMap k F)]
    congr 1
    abel
  have hn := (map_ne_zero (algebraMap k M)).mpr (sub_ne_zero.mpr (r.inj.ne hne.symm))
  have h := r.ord_sq w j
  rw [he, w.ord_add_eq_of_lt hn (r.parameter_ne i) (by rw [w.ord_algebraMap]; exact ht),
    w.ord_algebraMap] at h
  omega

variable [Algebra F A] [Algebra M A] [IsScalarTower F M A]

/-- Images of the chosen radicals in the closure. -/
noncomputable def roots (A : Type*) [Field A] [Algebra M A] (i : ι) : A :=
  algebraMap M A (r.y i)

omit [Algebra k M] [IsScalarTower k F M] in
theorem signs (g : Gal(A/F)) (i : ι) :
    g (r.roots A i) = r.roots A i ∨ g (r.roots A i) = -r.roots A i := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, roots, ← map_pow, r.sq, ← IsScalarTower.algebraMap_apply, g.commutes]

end Radicals

end Nyll.NeukirchUchida.Gonality
