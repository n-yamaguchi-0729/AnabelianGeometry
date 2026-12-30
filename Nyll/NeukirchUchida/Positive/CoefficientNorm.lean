/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.FieldTheory.RatFunc.Valuation

/-! # An integral order invariant under changes of the coefficient field -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open Polynomial

variable {C E : Type*} [Field C] [Field E]

private def changeCoefficients (e : C ≃+* C) : RatFunc C ≃+* RatFunc C :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)

private theorem coeff_poly (e : C ≃+* C) (p : C[X]) :
    changeCoefficients e (algebraMap C[X] (RatFunc C) p) =
      algebraMap C[X] (RatFunc C) (p.map e.toRingHom) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

open Classical in
private theorem order_poly (e : C ≃+* C) (p : C[X]) :
    RatFunc.inftyValuation C (changeCoefficients e (algebraMap C[X] (RatFunc C) p)) =
      RatFunc.inftyValuation C (algebraMap C[X] (RatFunc C) p) := by
  by_cases hp : p = 0
  · rw [hp, map_zero, map_zero]
  have hp' : p.map e.toRingHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := e.toRingHom) e.injective).mpr hp
  rw [coeff_poly, RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial C hp', RatFunc.inftyValuation.polynomial C hp,
    Polynomial.natDegree_map]

open Classical in
private theorem order_coeff (e : C ≃+* C) (x : RatFunc C) :
    RatFunc.inftyValuation C (changeCoefficients e x) = RatFunc.inftyValuation C x := by
  rw [← RatFunc.num_div_denom x, map_div₀, map_div₀, map_div₀, order_poly, order_poly]

variable [Algebra C E] [Algebra (RatFunc C) E] [IsScalarTower C (RatFunc C) E]

private theorem coeff_square (e : C ≃+* C) (f : E ≃+* E)
    (he : ∀ x : C, f (algebraMap C E x) = algebraMap C E (e x))
    (hf : f (algebraMap (RatFunc C) E RatFunc.X) = algebraMap (RatFunc C) E RatFunc.X) :
    (algebraMap (RatFunc C) E).comp (changeCoefficients e).toRingHom =
      f.toRingHom.comp (algebraMap (RatFunc C) E) := by
  apply RingHom.ext
  intro r
  have h (p : C[X]) : algebraMap (RatFunc C) E
        (changeCoefficients e (algebraMap C[X] (RatFunc C) p)) =
      f (algebraMap (RatFunc C) E (algebraMap C[X] (RatFunc C) p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
    | monomial n a =>
      rw [coeff_poly, Polynomial.map_monomial, RatFunc.algebraMap_monomial,
        RatFunc.algebraMap_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, hf]
      change algebraMap (RatFunc C) E (algebraMap C (RatFunc C) (e a)) * _ =
        f (algebraMap (RatFunc C) E (algebraMap C (RatFunc C) a)) * _
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, he]
  rw [← RatFunc.num_div_denom r, RingHom.comp_apply, RingHom.comp_apply]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_div₀, h]

open Classical in
/-- The degree of a norm to a rational function field is stable under
automorphisms preserving the coefficient field and the parameter. -/
theorem norm_order_invariant (e : C ≃+* C) (f : E ≃+* E)
    (he : ∀ x : C, f (algebraMap C E x) = algebraMap C E (e x))
    (hf : f (algebraMap (RatFunc C) E RatFunc.X) = algebraMap (RatFunc C) E RatFunc.X) (y : E) :
    RatFunc.inftyValuation C (Algebra.norm (RatFunc C) (f y)) =
      RatFunc.inftyValuation C (Algebra.norm (RatFunc C) y) := by
  have h := Algebra.norm_eq_of_equiv_equiv (changeCoefficients e) f (coeff_square e f he hf) y
  rw [← (changeCoefficients e).eq_symm_apply.mp h, order_coeff]

end Nyll.NeukirchUchida.Positive
