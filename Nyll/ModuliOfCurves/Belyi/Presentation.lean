/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Equation
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Presentation of the polynomial cover by a single monic equation

The two directions are given by the universal properties of the root
algebra and of localization. This identifies the maps over the same
punctured target.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Belyi

open Polynomial

variable {K : Type*} [Field K]

/-- The fiber equation over K[t, 1/(t(t-1))]. -/
def family (p : K[X]) : (Base K)[X] := equation (constants X) p (variableX X)

theorem base_domain (K : Type*) [Field K] : IsDomain (Base K) :=
  Localization.Away.isDomain (denominator_ne_zero (by rw [natDegree_X]; exact one_ne_zero))

variable {p : K[X]} (hp : p.natDegree ≠ 0)
include hp

theorem monic_family : (family p).Monic := by
  have := base_domain K
  exact monic_equation hp _ _

omit hp in
private theorem over_comp_constants : (over p).comp (constants X) = constants p :=
  RingHom.ext (over_constants p)

theorem eval_family : (family p).eval₂ (over p) (variableX p) = 0 := by
  rw [family, equation_root_iff hp, over_comp_constants, eval_res, over_X]

/-- Evaluate at the original coordinate. -/
def fromFamily : AdjoinRoot (family p) →+* Coords p :=
  AdjoinRoot.lift (over p) (variableX p) (eval_family hp)

omit hp in
/-- Evaluation at the universal root before inverting the denominator. -/
def atRoot (p : K[X]) : K[X] →+* AdjoinRoot (family p) :=
  eval₂RingHom ((AdjoinRoot.of (family p)).comp (constants X)) (AdjoinRoot.root (family p))

private theorem atRoot_p : atRoot p p = AdjoinRoot.of (family p) (variableX X) :=
  (equation_root_iff hp (constants X) (variableX X) _ _).mp
    (AdjoinRoot.eval₂_root (family p))

theorem atRoot_unit : IsUnit (atRoot p (p * (p - 1))) := by
  have hu := (invertible (X : K[X])).map (AdjoinRoot.of (family p))
  rw [map_mul, map_sub, map_one, atRoot_p hp]
  rw [map_mul, map_sub, map_one, map_mul, map_sub, map_one] at hu
  exact hu

/-- Substitute the universal root into functions on the open curve. -/
def toFamily : Coords p →+* AdjoinRoot (family p) :=
  IsLocalization.Away.lift (p * (p - 1)) (atRoot_unit hp)

theorem toFamily_res (q : K[X]) : toFamily hp (res p q) = atRoot p q :=
  IsLocalization.Away.lift_eq _ (atRoot_unit hp) q

theorem toFamily_constants (a : K) :
    toFamily hp (constants p a) = AdjoinRoot.of (family p) (constants X a) := by
  change toFamily hp (res p (C a)) = _
  rw [toFamily_res, atRoot, coe_eval₂RingHom, eval₂_C]
  rfl

theorem toFamily_var : toFamily hp (variableX p) = AdjoinRoot.root (family p) := by
  rw [variableX, toFamily_res, atRoot, coe_eval₂RingHom, eval₂_X]

theorem toFamily_over : (toFamily hp).comp (over p) = AdjoinRoot.of (family p) := by
  apply coords_ext
  · intro a
    rw [RingHom.comp_apply, over_constants, toFamily_constants]
  · rw [RingHom.comp_apply, over_X, toFamily_res, atRoot_p hp]

/-- The equation presents exactly the localization on the polynomial source. -/
def familyEquiv : AdjoinRoot (family p) ≃+* Coords p := by
  refine RingEquiv.ofRingHom (fromFamily hp) (toFamily hp) ?_ ?_
  · apply coords_ext
    · intro a
      rw [RingHom.comp_apply, toFamily_constants, fromFamily, AdjoinRoot.lift_of,
        over_constants, RingHom.id_apply]
    · rw [RingHom.comp_apply, toFamily_var, fromFamily, AdjoinRoot.lift_root, RingHom.id_apply]
  · refine AdjoinRoot.ringHom_ext ?_ ?_
    · rw [RingHom.comp_assoc, RingHom.id_comp,
        show (fromFamily hp).comp (AdjoinRoot.of (family p)) = over p from
          RingHom.ext fun _ => AdjoinRoot.lift_of (eval_family hp), toFamily_over]
    · rw [RingHom.comp_apply, fromFamily, AdjoinRoot.lift_root, toFamily_var, RingHom.id_apply]

theorem familyEquiv_base :
    (familyEquiv hp).toRingHom.comp (algebraMap (Base K) (AdjoinRoot (family p))) = over p :=
  RingHom.ext fun _ => AdjoinRoot.lift_of (eval_family hp)

end Nyll.ModuliOfCurves.Belyi
