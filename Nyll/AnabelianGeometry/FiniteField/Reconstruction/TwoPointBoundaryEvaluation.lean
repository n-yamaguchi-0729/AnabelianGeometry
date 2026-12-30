/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Generalized.LocalUnitNaturality
public import Nyll.JacobianVarieties.Generalized.TwoPoints
public import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-!
# Evaluation of the generalized Jacobian class at a pair of marks

For a principal divisor supported off the marks, the class in the
multiplicative kernel is the quotient of the two function values.
-/

public section

noncomputable section

namespace AlgebraicCurve.Modulus

open IsLocalRing

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem reducedJet_eq_of_value (v : Place K F) (n : ℕ) (hn : n = 1)
    (x : v.toValuationSubringˣ) (a : Kˣ)
    (h : v.HasValue ((x : v.toValuationSubring) : F) (a : K)) :
    Units.map (algebraMap K (v.toValuationSubring ⧸ (maximalIdeal v.toValuationSubring) ^ n)) a =
      LubinTate.Valuations.unitReduction ((maximalIdeal v.toValuationSubring) ^ n) x := by
  rw [hn, pow_one]
  apply Units.ext
  exact h.residue_eq.symm

variable {p q : Place K F} (hpq : p ≠ q) (hp : p.IsRational) (hq : q.IsRational)
  (f : (twoPoint p q).awayUnits)

private theorem twoPointCoordinates_of_hasValue (r : TwoPointSupport p q) (a : Kˣ)
    (h : r.val.HasValue (f.val : F) (a : K)) :
    twoPointCoordinates p q hpq hp hq ((twoPoint p q).jetMap f) r = a := by
  change (twoPointFiberEquiv p q hpq hp hq r).symm
    (((twoPoint p q).jetMap f) r) = a
  apply (twoPointFiberEquiv p q hpq hp hq r).injective
  rw [MulEquiv.apply_symm_apply]
  symm
  rw [twoPointFiberEquiv, Place.reducedJetScalarEquiv_apply]
  refine reducedJet_eq_of_value r.val _ ?_ ((twoPoint p q).localUnit f r.val r.property) a ?_
  · rcases twoPoint_support_cases p q r.val r.property with hr | hr
    · rw [hr, twoPoint_apply_left p q hpq]
    · rw [hr, twoPoint_apply_right p q hpq]
  · rw [localUnit_coe]
    exact h

variable [HasPrincipalDivisors K F]

/-- On the kernel supplied by a principal divisor the order of the
residues is the second divided by the first. -/
theorem twoPointKernelEquiv_jetMap_of_hasValue (a b : Kˣ)
    (ha : p.HasValue (f.val : F) (a : K)) (hb : q.HasValue (f.val : F) (b : K)) :
    twoPointKernelEquiv p q hpq hp hq
      ((twoPoint p q).jetBoundaryToKernel ((twoPoint p q).jetMap f)) = b / a := by
  have hc := constantsAreBase_of_exists_isRational p hp (by
    rw [p.isRational_iff_deg_eq_one.mp hp]
    exact one_ne_zero)
  rw [twoPointKernelEquiv, MulEquiv.trans_apply, ← localUnitQuotientEquivKernel_mk _ hc,
    MulEquiv.symm_apply_apply, twoPointLocalUnitQuotientEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk]
  exact congrArg₂ (· / ·)
    (twoPointCoordinates_of_hasValue hpq hp hq f (twoPointRight p q hpq) b hb)
    (twoPointCoordinates_of_hasValue hpq hp hq f (twoPointLeft p q hpq) a ha)

end AlgebraicCurve.Modulus
