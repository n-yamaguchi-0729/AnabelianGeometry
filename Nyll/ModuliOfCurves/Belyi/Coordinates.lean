/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Polynomial
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Polynomial covers of the punctured affine line

Write A(p) for K[x, 1/(p(x)(p(x)-1))]. A substitution q gives a
homomorphism A(p) → A(p ∘ q) over the base ring A(X).
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

variable {K : Type*} [Field K]

/-- Remove the fibers of zero and one. -/
abbrev Coords (p : K[X]) := Localization.Away (p * (p - 1))

/-- The polynomial restriction map on the source of a cover. -/
abbrev res (p : K[X]) : K[X] →+* Coords p := algebraMap _ _

/-- The coefficient homomorphism of the punctured affine line. -/
def constants (p : K[X]) : K →+* Coords p := (res p).comp C

/-- The affine coordinate on the source of the cover. -/
def variableX (p : K[X]) : Coords p := res p X

theorem invertible (p : K[X]) : IsUnit (res p (p * (p - 1))) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem denominator_ne_zero {p : K[X]} (hp : p.natDegree ≠ 0) : p * (p - 1) ≠ 0 := by
  apply mul_ne_zero
  · intro h
    exact hp (by rw [h, natDegree_zero])
  · intro h
    exact hp (by rw [sub_eq_zero.mp h, natDegree_one])

theorem res_injective {p : K[X]} (hp : p.natDegree ≠ 0) : Function.Injective (res p) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors
    (denominator_ne_zero hp))

variable {R : Type*} [CommRing R]

theorem coords_ext {p : K[X]} {u v : Coords p →+* R}
    (hc : ∀ a, u (constants p a) = v (constants p a))
    (hx : u (variableX p) = v (variableX p)) : u = v :=
  IsLocalization.ringHom_ext (Submonoid.powers (p * (p - 1))) (Polynomial.ringHom_ext hc hx)

theorem eval_res (p q : K[X]) :
    q.eval₂ (constants p) (variableX p) = res p q := by
  rw [constants, variableX, ← hom_eval₂, eval₂_C_X]

/-- The pullback of a function by the polynomial q. -/
def substitute (p q : K[X]) : Coords p →+* Coords (p.comp q) :=
  IsLocalization.Away.lift (p * (p - 1)) (g := (res (p.comp q)).comp (aeval q).toRingHom) (by
    rw [RingHom.comp_apply, map_mul, map_sub, map_one]
    change IsUnit (res (p.comp q) (aeval q p * (aeval q p - 1)))
    rw [← comp_eq_aeval]
    exact invertible (p.comp q))

theorem substitute_res (p q f : K[X]) :
    substitute p q (res p f) = res (p.comp q) (f.comp q) := by
  rw [substitute, IsLocalization.Away.lift_eq, RingHom.comp_apply, comp_eq_aeval]
  rfl

theorem substitute_constants (p q : K[X]) (a : K) :
    substitute p q (constants p a) = constants (p.comp q) a := by
  change substitute p q (res p (C a)) = res (p.comp q) (C a)
  rw [substitute_res, C_comp]

theorem substitute_X (p q : K[X]) : substitute p q (variableX p) = res (p.comp q) q := by
  rw [variableX, substitute_res, X_comp]

/-- The coordinate ring of the line punctured at zero and one. -/
abbrev Base (K : Type*) [Field K] := Coords (X : K[X])

/-- The structure map on coordinate rings sends the base coordinate to p. -/
def over (p : K[X]) : Base K →+* Coords p :=
  IsLocalization.Away.lift (X * (X - 1) : K[X]) (g := (res p).comp (aeval p).toRingHom) (by
    rw [RingHom.comp_apply, map_mul, map_sub, map_one]
    change IsUnit (res p (aeval p X * (aeval p X - 1)))
    rw [aeval_X]
    exact invertible p)

theorem over_constants (p : K[X]) (a : K) : over p (constants X a) = constants p a := by
  change over p (res X (C a)) = res p (C a)
  rw [over, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  change res p (aeval p (C a)) = _
  rw [aeval_C, algebraMap_eq]

theorem over_X (p : K[X]) : over p (variableX X) = res p p := by
  rw [variableX, over, IsLocalization.Away.lift_eq, RingHom.comp_apply]
  exact congrArg (res p) (aeval_X p)

theorem substitute_over (p q : K[X]) :
    (substitute p q).comp (over p) = over (p.comp q) := by
  apply coords_ext
  · intro a
    rw [RingHom.comp_apply, over_constants, over_constants, substitute_constants]
  · rw [RingHom.comp_apply, over_X, over_X, substitute_res]

end Nyll.ModuliOfCurves.Belyi
