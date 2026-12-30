/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Geometry.WeilReciprocityAlgClosed
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Degree.IsRationalAlgClosed
public import Nyll.AlgebraicCurves.Divisors.Evaluation

/-! # Actual roots from Weil reciprocity

Division divisors produce explicit roots by evaluation. The pointed formula
retains the basepoint normalization, with no condition on the characteristic.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A root of a function with divisor `n • D` has the actual pullback
of `D` as its divisor. Ramification is retained in the pullback. -/
theorem ord_eq_pullback_of_pow_eq_algebraMap
    {L : Type*} [Field L] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra.IsIntegral F L] [HasPrincipalDivisors K L]
    {n : ℕ} [NeZero n] {f : F} {D : Divisor K F}
    (hfD : ∀ v : Place K F, v.ord f = n * D v)
    {h : L} (hh : h ^ n = algebraMap F L f) :
    ∀ w : Place K L, w.ord h = pullback L D w := by
  have orders (v : Place K F) : ((n : ℤ) • D) v = v.ord f := by
    rw [_root_.smul_apply, smul_eq_mul, hfD]
  intro w
  have lifted := pullback_apply_eq_ord (F' := L) (f := f) (D := (n : ℤ) • D) orders w
  rw [map_zsmul, _root_.smul_apply, smul_eq_mul, ← hh, ← zpow_natCast, w.ord_zpow] at lifted
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℤ) ≠ 0) lifted.symm

section ClosedCurve

variable [IsAlgClosed K] [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  [FiniteDimensional (RatFunc K) F] [HasPrincipalDivisors K F]

/-- The explicit evaluation root associated with a divisor division relation.
The assumptions prescribe divisors of actual functions; reciprocity proves
the root equation. -/
theorem evaluation_quotient_pow
    (n : ℕ) (D E B : Divisor K F) (f g : F) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfdiv : ∀ v : Place K F, v.ord f = (n : ℤ) * D v)
    (hgdiv : ∀ v : Place K F, v.ord g = (n : ℤ) * E v - B v)
    (hDE : ∀ v : Place K F, D v = 0 ∨ E v = 0)
    (hDB : ∀ v : Place K F, D v = 0 ∨ B v = 0) :
    (evalFun f E / evalFun g D) ^ n = evalFun f B := by
  have vanishes (v : Place K F) (active : D v ≠ 0) : v.ord g = 0 := by
    rw [hgdiv, (hDE v).resolve_left active, (hDB v).resolve_left active, mul_zero, sub_self]
  have regular (v : Place K F) (away : D v = 0) : v.evalAt f ≠ 0 :=
    v.evalAt_ne_zero v.isRational_of_isAlgClosed hf (by rw [hfdiv, away, mul_zero])
  have alongB (v : Place K F) (hv : v ∈ B.support) : v.evalAt f ≠ 0 :=
    regular v ((hDB v).resolve_right (Finsupp.mem_support_iff.mp hv))
  have alongE (v : Place K F) (hv : v ∈ ((n : ℤ) • E).support) : v.evalAt f ≠ 0 :=
    regular v ((hDE v).resolve_right
      (Finsupp.mem_support_iff.mp (support_smul_subset (n : ℤ) E hv)))
  have disjoint (v : Place K F) : v.ord f = 0 ∨ v.ord g = 0 := by
    rcases eq_or_ne (D v) 0 with hz | hn
    · exact Or.inl (by rw [hfdiv, hz, mul_zero])
    · exact Or.inr (vanishes v hn)
  have reciprocity := weilReciprocity_of_isAlgClosed K F f g ((n : ℤ) • D)
    ((n : ℤ) • E - B) hf hg
    (fun v => by rw [hfdiv, _root_.smul_apply, smul_eq_mul])
    (fun v => by rw [hgdiv, sub_apply, _root_.smul_apply, smul_eq_mul])
    disjoint (fun v _ => v.isRational_of_isAlgClosed) (fun v _ => v.isRational_of_isAlgClosed)
  rw [evalFun_sub_of_forall_ne_zero f alongE alongB, evalFun_natCast_smul_divisor,
    evalFun_natCast_smul_divisor] at reciprocity
  have denom : evalFun g D ≠ 0 := evalFun_ne_zero_of_ord_eq_zero hg
    (fun v _ => v.isRational_of_isAlgClosed)
    (fun v hv => vanishes v (Finsupp.mem_support_iff.mp hv))
  rw [div_pow, div_eq_iff (pow_ne_zero n denom), mul_comm (evalFun f B)]
  exact (div_eq_iff (evalFun_ne_zero alongB)).mp reciprocity

/-- For the difference of two actual rational places, the evaluation root
has the exact basepoint normalization `f(x) / f(ε)`. -/
theorem evaluation_quotient_pow_points
    (n : ℕ) (D E : Divisor K F) (x ε : Place K F) (f g : F)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hfdiv : ∀ v : Place K F, v.ord f = (n : ℤ) * D v)
    (hgdiv : ∀ v : Place K F, v.ord g = (n : ℤ) * E v -
      (Finsupp.single x 1 + Finsupp.single ε (-1) : Divisor K F) v)
    (hDE : ∀ v : Place K F, D v = 0 ∨ E v = 0)
    (hDx : D x = 0) (hDε : D ε = 0) :
    (evalFun f E / evalFun g D) ^ n = x.evalAt f / ε.evalAt f := by
  classical
  let B : Divisor K F := Finsupp.single x 1 + Finsupp.single ε (-1)
  have away (v : Place K F) (hv : v ∈ B.support) : D v = 0 := by
    change v ∈ (Finsupp.single x 1 + Finsupp.single ε (-1) : Divisor K F).support at hv
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with left | right
    · exact (congrArg D (Finset.mem_singleton.mp (Finsupp.support_single_subset left))).trans hDx
    · exact (congrArg D (Finset.mem_singleton.mp (Finsupp.support_single_subset right))).trans hDε
  have separation (v : Place K F) : D v = 0 ∨ B v = 0 := by
    rcases eq_or_ne (B v) 0 with zero | nz
    · exact Or.inr zero
    · exact Or.inl (away v (Finsupp.mem_support_iff.mpr nz))
  have regular (v : Place K F) (zero : D v = 0) : v.evalAt f ≠ 0 :=
    v.evalAt_ne_zero v.isRational_of_isAlgClosed hf (by rw [hfdiv, zero, mul_zero])
  exact (evaluation_quotient_pow n D E B f g hf hg hfdiv hgdiv hDE separation).trans
    (evalFun_single_sub_single f (regular x hDx) (regular ε hDε))

end ClosedCurve

end AlgebraicCurve.Divisor
