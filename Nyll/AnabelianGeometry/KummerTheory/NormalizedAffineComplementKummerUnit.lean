/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Constants.RatFuncConstantExtensionOrders
public import Nyll.AlgebraicCurves.Places.Evaluation.Value
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncEvalAtPlaceOfPointAlgebraMap
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncOrdXSubC
public import Nyll.JacobianVarieties.Kummer.OpenDivisorResidues
public import Mathlib.Tactic.NormNum

/-!
# The actual affine-complement Kummer function

The coordinate 1 - X/b has boundary orders 1 and -1 at b and infinity.
Its evaluation at every finite point is the literal complement scalar, and
at zero it is one. The same function is retained on extending constants.
-/

@[expose] public section

noncomputable section
attribute [local instance] Classical.propDecidable Polynomial.algebra

open AlgebraicCurve AlgebraicCurve.RationalFunctionField
open scoped RatFunc

namespace AnabelianGeometry.KummerTheory

variable {k : Type} [Field k]

/-- The coordinate on the twice-punctured line, normalized at zero. -/
def affineComplementCoordinate (b : kˣ) : RatFunc k :=
  1 - RatFunc.X / algebraMap k (RatFunc k) (b : k)

private theorem neg_inv_mul_sub_eq_complement {F : Type} [Field F]
    (a b : F) (hb : b ≠ 0) : -b⁻¹ * (a - b) = 1 - a / b := by
  rw [mul_sub, neg_mul, neg_mul, inv_mul_cancel₀ hb, sub_neg_eq_add,
    add_comm, div_eq_mul_inv, mul_comm b⁻¹ a, sub_eq_add_neg]

private theorem affineComplementCoordinate_factor (b : kˣ) :
    affineComplementCoordinate b = algebraMap k (RatFunc k) (-(b : k)⁻¹) *
      algebraMap (Polynomial k) (RatFunc k) (Polynomial.X - Polynomial.C (b : k)) := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    map_neg, map_inv₀]
  exact (neg_inv_mul_sub_eq_complement RatFunc.X _
    ((map_ne_zero (algebraMap k (RatFunc k))).mpr b.ne_zero)).symm

/-- The normalized function is a nonzero rational function. -/
theorem affineComplementCoordinate_ne_zero (b : kˣ) :
    affineComplementCoordinate b ≠ 0 := by
  rw [affineComplementCoordinate_factor]
  exact mul_ne_zero ((map_ne_zero (algebraMap k (RatFunc k))).mpr
      (neg_ne_zero.mpr (inv_ne_zero b.ne_zero)))
    (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _))

/-- The original rational function has exactly one simple zero and one simple pole. -/
theorem affineComplementCoordinate_ord (b : kˣ) (V : Place k (RatFunc k)) :
    V.ord (affineComplementCoordinate b) =
      (if V = placeOfPoint k (b : k) then 1 else 0) -
        (if V = placeInfty k then 1 else 0) := by
  classical
  rw [affineComplementCoordinate_factor,
    V.ord_mul ((map_ne_zero (algebraMap k (RatFunc k))).mpr
        (neg_ne_zero.mpr (inv_ne_zero b.ne_zero)))
      (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)),
    V.ord_algebraMap, zero_add, ord_X_sub_C]
  simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  split_ifs <;> norm_num

/-- Every finite rational point specializes the original function to the
affine-complement scalar. -/
theorem affineComplementCoordinate_hasValue (b : kˣ) (a : k) :
    (placeOfPoint k a).HasValue (affineComplementCoordinate b) (1 - a / (b : k)) := by
  let V := placeOfPoint k a
  let f : Polynomial k := Polynomial.X - Polynomial.C (b : k)
  have hmem : algebraMap (Polynomial k) (RatFunc k) f ∈ V.toValuationSubring := by
    change _ ∈ (placeOfPoint k a).toValuationSubring
    rw [placeOfPoint_eq_ofHeightOneSpectrum]
    exact algebraMap_mem_ofHeightOneSpectrum k _ f
  have hrat : V.IsRational := (Place.isRational_iff_deg_eq_one V).mpr (deg_placeOfPoint k a)
  have hvalue : V.HasValue (algebraMap (Polynomial k) (RatFunc k) f) (a - (b : k)) := by
    have he : V.evalAt (algebraMap (Polynomial k) (RatFunc k) f) = a - (b : k) := by
      change (placeOfPoint k a).evalAt (algebraMap (Polynomial k) (RatFunc k) f) = _
      rw [evalAt_placeOfPoint_algebraMap]
      change (Polynomial.X - Polynomial.C (b : k)).eval a = _
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact ⟨hmem, (V.algebraMap_evalAt hrat hmem).symm.trans (congrArg _ he)⟩
  have h := (Place.hasValue_algebraMap V (-(b : k)⁻¹)).mul hvalue
  rw [neg_inv_mul_sub_eq_complement a _ b.ne_zero] at h
  rw [affineComplementCoordinate_factor]
  exact h

/-- In particular the reference point at zero supplies the value one. -/
theorem affineComplementCoordinate_hasValue_zero (b : kˣ) :
    (placeOfPoint k 0).HasValue (affineComplementCoordinate b) 1 := by
  simpa only [zero_div, sub_zero] using affineComplementCoordinate_hasValue b 0

/-- If the zero and pole are removed, the normalized affine-complement
function is an original open Kummer unit at every positive exponent. -/
def normalizedAffineComplementKummerUnit (n : ℕ+) (S : Set (Place k (RatFunc k)))
    (b : kˣ) (hb : placeOfPoint k (b : k) ∈ S) (hI : placeInfty k ∈ S) :
    Pic0.openKummerUnits k (RatFunc k) S n := by
  refine ⟨Units.mk0 (affineComplementCoordinate b) (affineComplementCoordinate_ne_zero b), ?_⟩
  intro V hV
  have hne_b : V ≠ placeOfPoint k (b : k) := fun h => hV (h.symm ▸ hb)
  have hne_I : V ≠ placeInfty k := fun h => hV (h.symm ▸ hI)
  change (n : ℤ) ∣ V.ord (affineComplementCoordinate b)
  rw [affineComplementCoordinate_ord, ite_eq_right hne_b, ite_eq_right hne_I, sub_zero]
  exact dvd_zero _

/-- The original unit has the literal affine-complement coordinate. -/
@[simp] theorem normalizedAffineComplementKummerUnit_val (n : ℕ+)
    (S : Set (Place k (RatFunc k))) (b : kˣ)
    (hb : placeOfPoint k (b : k) ∈ S) (hI : placeInfty k ∈ S) :
    ((normalizedAffineComplementKummerUnit n S b hb hI).val : RatFunc k) =
      affineComplementCoordinate b := rfl

/-- Boundary inertia of this Kummer unit has the two named residue values. -/
theorem normalizedAffineComplementKummerUnit_residue (n : ℕ+)
    (S : Set (Place k (RatFunc k))) (b : kˣ)
    (hb : placeOfPoint k (b : k) ∈ S) (hI : placeInfty k ∈ S) (V : S) :
    (Pic0.openKummerResidue S n (normalizedAffineComplementKummerUnit n S b hb hI)).toAdd V =
      (if V.val = placeOfPoint k (b : k) then 1 else 0) -
        (if V.val = placeInfty k then 1 else 0) := by
  change (V.val.ord (affineComplementCoordinate b) : ZMod (n : ℕ)) = _
  rw [affineComplementCoordinate_ord]
  split_ifs <;> norm_num

/-- Constant extension retains the literal normalized Kummer function. -/
theorem affineComplementCoordinate_constantExtension {L : Type} [Field L] [Algebra k L]
    (b : kˣ) :
    algebraMap (RatFunc k) (RatFunc L) (affineComplementCoordinate b) =
      affineComplementCoordinate (Units.map (algebraMap k L).toMonoidHom b) := by
  have hcoeff :
      algebraMap (RatFunc k) (RatFunc L) (algebraMap k (RatFunc k) (b : k)) =
        algebraMap L (RatFunc L) (algebraMap k L (b : k)) :=
    (IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc L) (b : k)).symm.trans
      (IsScalarTower.algebraMap_apply k L (RatFunc L) (b : k))
  rw [affineComplementCoordinate, affineComplementCoordinate, map_sub, map_one, map_div₀,
    ratFunc_constantExtension_map_X, hcoeff]
  rfl

end AnabelianGeometry.KummerTheory
