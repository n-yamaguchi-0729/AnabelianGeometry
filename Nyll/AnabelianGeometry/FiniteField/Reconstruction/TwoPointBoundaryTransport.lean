/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.GroupWithZero.WithZero
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.TwoPointBoundaryEvaluation

/-!
# Multiplicative transport at two marked points

The restriction to the kernel of the ordinary Picard projection
carries ratios of evaluations of corresponding functions.
-/

public section

noncomputable section

namespace AlgebraicCurve.Modulus

variable {K F G : Type*} [Field K] [Field F] [Field G] [Algebra K F] [Algebra K G]
  [HasPrincipalDivisors K F] [HasPrincipalDivisors K G]

/-- Restriction to the multiplicative form of the ordinary Picard kernel. -/
def projectionKernelTransport {m : Modulus K F} {n : Modulus K G}
    (φ : m.ClassGroupZero ≃+ n.ClassGroupZero)
    (h : ∀ z, n.toPic0 (φ z) = 0 ↔ m.toPic0 z = 0) :
    Multiplicative m.toPic0.ker ≃* Multiplicative n.toPic0.ker where
  toFun x := Multiplicative.ofAdd ⟨φ x.toAdd.val, (h _).mpr x.toAdd.property⟩
  invFun y := Multiplicative.ofAdd ⟨φ.symm y.toAdd.val, (h _).mp (by
    rw [φ.apply_symm_apply]
    exact y.toAdd.property)⟩
  left_inv x := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact φ.symm_apply_apply x.toAdd.val
  right_inv y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact φ.apply_symm_apply y.toAdd.val
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact map_add φ x.toAdd.val y.toAdd.val

variable {p q : Place K F} {r s : Place K G}
  (hpq : p ≠ q) (hrs : r ≠ s)
  (hp : p.IsRational) (hq : q.IsRational) (hr : r.IsRational) (hs : s.IsRational)
  (φ : (twoPoint p q).ClassGroupZero ≃+ (twoPoint r s).ClassGroupZero)
  (h : ∀ z, (twoPoint r s).toPic0 (φ z) = 0 ↔ (twoPoint p q).toPic0 z = 0)

/-- The map on multiplicative coordinates, extended by zero. -/
def twoPointScalarTransport : K ≃* K := by
  classical
  let e := ((twoPointKernelEquiv p q hpq hp hq).symm.trans
    (projectionKernelTransport φ h)).trans (twoPointKernelEquiv r s hrs hr hs)
  exact (WithZero.withZeroUnitsEquiv.symm.trans
    (MulEquiv.withZero e)).trans WithZero.withZeroUnitsEquiv

/-- A transported principal boundary gives an equality of ratios in the scalar field. -/
theorem twoPointScalarTransport_ratio (f : (twoPoint p q).awayUnits)
    (g : (twoPoint r s).awayUnits) (a b c d : Kˣ)
    (ha : p.HasValue (f.val : F) (a : K)) (hb : q.HasValue (f.val : F) (b : K))
    (hc : r.HasValue (g.val : G) (c : K)) (hd : s.HasValue (g.val : G) (d : K))
    (he : φ ((twoPoint p q).unitBoundary (Additive.ofMul f)) =
      (twoPoint r s).unitBoundary (Additive.ofMul g)) :
    twoPointScalarTransport hpq hrs hp hq hr hs φ h ((b : K) / (a : K)) =
      (d : K) / (c : K) := by
  classical
  let x := (twoPoint p q).jetBoundaryToKernel ((twoPoint p q).jetMap f)
  let y := (twoPoint r s).jetBoundaryToKernel ((twoPoint r s).jetMap g)
  have he' : projectionKernelTransport φ h x = y := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change φ ((twoPoint p q).jetBoundary ((twoPoint p q).jetMap f)).toAdd =
      ((twoPoint r s).jetBoundary ((twoPoint r s).jetMap g)).toAdd
    rw [jetBoundary_jetMap, jetBoundary_jetMap]
    exact he
  have hx : twoPointKernelEquiv p q hpq hp hq x = b / a :=
    twoPointKernelEquiv_jetMap_of_hasValue hpq hp hq f a b ha hb
  have hy : twoPointKernelEquiv r s hrs hr hs y = d / c :=
    twoPointKernelEquiv_jetMap_of_hasValue hrs hr hs g c d hc hd
  rw [← Units.val_div_eq_div_val, ← Units.val_div_eq_div_val, ← hx, ← hy, twoPointScalarTransport,
    MulEquiv.trans_apply, MulEquiv.trans_apply, WithZero.withZeroUnitsEquiv_symm_apply_coe]
  exact congrArg (fun z => (twoPointKernelEquiv r s hrs hr hs z : K))
    ((congrArg (projectionKernelTransport φ h)
      ((twoPointKernelEquiv p q hpq hp hq).symm_apply_apply x)).trans he')

end AlgebraicCurve.Modulus
