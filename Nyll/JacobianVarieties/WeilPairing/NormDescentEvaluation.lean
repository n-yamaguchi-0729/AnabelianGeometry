/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Divisors.KummerRootEvaluation
public import Nyll.AlgebraicCurves.Divisors.Maps.EvaluationMaps
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Geometry.WeilReciprocityAlgClosed
public import Nyll.AlgebraicCurves.Places.Evaluation.SemilinearEvaluation
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition
public import Nyll.JacobianVarieties.Pic0.MkEqNotMemSupport
public import Nyll.JacobianVarieties.WeilPairing.Shift

/-!
# The Weil evaluation of a norm descent divisor

Let `hⁿ = f` and `σ(h) = ζ h` in a finite separable function-field
extension. If a norm preimage of `g` has divisor
`σ⁻¹ C - C + n B`, with `B` pushing forward to `E`, Weil reciprocity
computes `f(E) / g(D) = ζ ^ (-degree C)`.

Moving the first divisor away from the finite supports supplies the
evaluation conditions, without changing the given descent divisor `C`
or its degree. This arithmetic statement does not identify `C` with a
divisor extracted from the native covering cup cocycle.
-/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace AlgebraicCurve.Divisor

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A constant eigenvalue evaluates on a displaced rational divisor as
its degree power. The inverse automorphism fixes the orientation. -/
theorem evalFun_inverse_displacement
    (σ : L ≃ₐ[K] L) (C : Divisor K L) {h : L} (hh : h ≠ 0)
    {ζ : K} (hζ : ζ ≠ 0) (hσ : σ h = algebraMap K L ζ * h)
    (hrat : ∀ w ∈ C.support, w.IsRational)
    (hC : ∀ w ∈ C.support, w.ord h = 0) :
    evalFun h (SemilinearAut.ofAlgAut σ.symm • C - C) = ζ ^ degree C := by
  let t := SemilinearAut.ofAlgAut σ.symm
  have cancel : t • σ h = h := σ.symm_apply_apply _
  have regular (w : Place K L) (hw : w ∈ C.support) : w.ord (σ h) = 0 := by
    rw [hσ, w.ord_mul ((_root_.map_ne_zero (algebraMap K L)).mpr hζ) hh,
      w.ord_algebraMap, hC w hw,
      zero_add]
  have nz (w : Place K L) (hw : w ∈ C.support) : w.evalAt h ≠ 0 :=
    w.evalAt_ne_zero (hrat w hw) hh (hC w hw)
  have shifted (w : Place K L) (hw : w ∈ (t • C).support) : w.evalAt h ≠ 0 := by
    obtain ⟨v, rfl⟩ := MulAction.surjective t w
    have hv : v ∈ C.support := by
      rwa [Finsupp.mem_support_iff, SemilinearAut.divisor_smul_apply_smul,
        ← Finsupp.mem_support_iff] at hw
    apply (t • v).evalAt_ne_zero (SemilinearAut.isRational_support_smul t C hrat _ hw) hh
    exact (congrArg (t • v).ord cancel.symm).trans
      ((SemilinearAut.ord_smul t v (σ h)).trans (regular v hv))
  have act := SemilinearAut.evalFun_smul t C hrat
    (fun v hv => v.mem_of_ord_nonneg ((_root_.map_ne_zero σ).mpr hh) (regular v hv).ge)
  rw [cancel, SemilinearAut.baseAut_ofAlgAut] at act
  change evalFun h (t • C) = evalFun (σ h) C at act
  rw [evalFun_sub_of_forall_ne_zero h shifted nz, act, hσ,
    evalFun_mul_of_forall_mem hrat (fun v _ => v.algebraMap_mem' ζ)
      (fun v hv => v.mem_of_ord_nonneg hh (hC v hv).ge),
    evalFun_constants C hrat hζ, mul_div_cancel_right₀ _ (evalFun_ne_zero nz)]

end AlgebraicCurve.Divisor

namespace AlgebraicCurve.WeilDatum

variable {K F L : Type*} [Field K] [IsAlgClosed K] [Field F] [Field L]
  [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
  [FiniteDimensional (RatFunc K) F]
  [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
  [FiniteDimensional (RatFunc K) L] [HasPrincipalDivisors K L]

/-- The degree of a divisor in an actual norm descent relation computes
the original divisorial Weil pairing. No cohomological pairing identity
is assumed. -/
theorem pairing_eq_rootAction_degree_of_disjoint
    {n : ℕ} [NeZero n] (d : WeilDatum K F n)
    {h u : L} (hh : h ^ n = algebraMap F L d.f₁) (hu : u ≠ 0)
    (σ : L ≃ₐ[F] L) {ζ : K} (hσ : σ h = algebraMap K L ζ * h)
    (B C : Divisor K L)
    (hB : Divisor.pushforward F B = d.D₂) (hNorm : Algebra.norm F u = d.f₂)
    (hdiv : ∀ w : Place K L, w.ord u =
      (SemilinearAut.ofAlgAut (σ.symm.restrictScalars K) • C - C + (n : ℤ) • B) w)
    (hDB : ∀ w ∈ B.support, d.D₁ (w.restrict F) = 0)
    (hDC : ∀ w ∈ C.support, d.D₁ (w.restrict F) = 0) :
    d.pairing = ζ ^ (-Divisor.degree C) := by
  classical
  have : Algebra.IsIntegral F L := Algebra.IsIntegral.of_finite F L
  let t := SemilinearAut.ofAlgAut (σ.symm.restrictScalars K)
  let P := Divisor.pullback L d.D₁
  let Q := (n : ℤ) • B
  let R := C - t • C
  have root : h ≠ 0 := fun zero =>
    ((_root_.map_ne_zero (algebraMap F L)).mpr d.f₁_ne_zero)
      (hh.symm.trans ((congrArg (· ^ n) zero).trans (zero_pow (NeZero.ne n))))
  have scalar : ζ ≠ 0 := by
    intro hz
    apply (_root_.map_ne_zero σ).mpr root
    rw [hσ, hz, map_zero, zero_mul]
  have ord := Divisor.ord_eq_pullback_of_pow_eq_algebraMap d.ord_f₁ hh
  have formula (w : Place K L) : w.ord u = Q w - R w := by
    rw [hdiv]
    change (t • C - C + Q) w = Q w - (C - t • C) w
    rw [add_apply, sub_apply, sub_apply,
      sub_eq_add_neg (Q w), neg_sub, add_comm]
  have offB (w : Place K L) (hw : d.D₁ (w.restrict F) ≠ 0) : Q w = 0 :=
    Finsupp.notMem_support_iff.mp fun hq =>
      hw (hDB w (Divisor.support_smul_subset _ _ hq))
  have offC (w : Place K L) (hw : d.D₁ (w.restrict F) ≠ 0) : C w = 0 :=
    Finsupp.notMem_support_iff.mp fun hc => hw (hDC w hc)
  have offR (w : Place K L) (hw : d.D₁ (w.restrict F) ≠ 0) : R w = 0 := by
    obtain ⟨v, rfl⟩ := MulAction.surjective t w
    have eq : (t • v).restrict F = v.restrict F := Place.restrict_ofAlgAut_smul σ.symm v
    change (C - t • C) (t • v) = 0
    rw [sub_apply, SemilinearAut.divisor_smul_apply_smul, offC _ hw,
      offC v (by rwa [← eq]), sub_self]
  have disj (w : Place K L) : P w = 0 ∨ d.D₁ (w.restrict F) ≠ 0 := by
    by_cases hz : d.D₁ (w.restrict F) = 0
    · left
      change Divisor.pullback L d.D₁ w = 0
      rw [Divisor.pullback_apply, hz, mul_zero]
    exact Or.inr hz
  -- At level one the quotient formula directly evaluates the residual divisor R.
  have quotient := Divisor.evaluation_quotient_pow 1 P Q R h u root hu
    (fun w => by rw [Nat.cast_one, one_mul]; exact ord w)
    (fun w => by rw [Nat.cast_one, one_mul]; exact formula w)
    (fun w => (disj w).imp_right (offB w)) (fun w => (disj w).imp_right (offR w))
  rw [pow_one] at quotient
  have onSupport (w : Place K L) (hz : d.D₁ (w.restrict F) = 0) : w.ord h = 0 := by
    rw [ord, Divisor.pullback_apply, hz, mul_zero]
  have num : Divisor.evalFun d.f₁ d.D₂ = Divisor.evalFun h Q := by
    rw [← hB, ← Divisor.evalFun_algebraMap_pushforward d.f₁_ne_zero B
      (fun w _ => w.isRational_of_isAlgClosed)
      (fun w _ => (w.restrict F).isRational_of_isAlgClosed)
      (fun w hw => d.left.regular _ (Finsupp.notMem_support_iff.mpr (hDB w hw))),
      ← hh, ← zpow_natCast h n,
      Divisor.evalFun_zpow_left_of_ord_eq_zero root _ (fun w _ => w.isRational_of_isAlgClosed)
        (fun w hw => onSupport w (hDB w hw))]
    exact (Divisor.evalFun_zsmul_divisor h B _).symm
  have den : Divisor.evalFun u P = Divisor.evalFun d.f₂ d.D₁ := by
    rw [← hNorm]
    refine Divisor.evalFun_pullback hu d.D₁ d.left.split
      (fun _ _ w _ => w.isRational_of_isAlgClosed) ?_
    intro v hv w hw
    have active : d.D₁ (w.restrict F) ≠ 0 := by
      rw [Place.mem_fiber.mp hw]
      exact Finsupp.mem_support_iff.mp hv
    rw [formula, offB w active, offR w active, sub_self]
  have residual := Divisor.evalFun_inverse_displacement (σ.restrictScalars K) C root scalar hσ
    (fun w _ => w.isRational_of_isAlgClosed) (fun w hw => onSupport w (hDC w hw))
  have opposite : R = (-1 : ℤ) • (t • C - C) := by
    rw [neg_one_zsmul, neg_sub]
  erw [pairing, num, ← den, quotient, opposite, Divisor.evalFun_zsmul_divisor, residual,
    zpow_neg_one, zpow_neg]

/-- An arbitrary norm descent divisor computes the Weil pairing. Moving
the first divisor away from the finite supports supplies all evaluation
conditions; the degree of the given descent divisor `C` is unchanged. -/
theorem pairing_eq_rootAction_degree [HasPrincipalDivisors K F]
    {n : ℕ} [NeZero n] (d : WeilDatum K F n)
    {h u : L} (hh : h ^ n = algebraMap F L d.f₁) (hu : u ≠ 0)
    (σ : L ≃ₐ[F] L) {ζ : K} (hσ : σ h = algebraMap K L ζ * h)
    (B C : Divisor K L)
    (hB : Divisor.pushforward F B = d.D₂) (hNorm : Algebra.norm F u = d.f₂)
    (hdiv : ∀ w : Place K L, w.ord u =
      (SemilinearAut.ofAlgAut (σ.symm.restrictScalars K) • C - C + (n : ℤ) • B) w) :
    d.pairing = ζ ^ (-Divisor.degree C) := by
  classical
  let bad := (B.support ∪ C.support).image (fun w => w.restrict F)
  obtain ⟨A, eqA, outside⟩ :=
    Pic0.exists_mk_eq_forall_notMem_support (Pic0.mk d.degZeroLeft) (bad ∪ d.D₂.support)
  have principal : (A.val - d.D₁).IsPrincipal :=
    (Pic0.mk_eq_zero_iff (A - d.degZeroLeft)).mp
      (show Pic0.mk A - Pic0.mk d.degZeroLeft = 0 from sub_eq_zero.mpr eqA)
  obtain ⟨r, hr, divr⟩ := principal
  have avoid : Disjoint A.val.support d.D₂.support :=
    Finset.disjoint_left.mpr fun {v} hv h => outside v hv (Finset.mem_union_right _ h)
  have away (w : Place K L) (hw : w ∈ B.support ∪ C.support) : A.val (w.restrict F) = 0 :=
    Finsupp.notMem_support_iff.mp fun hv =>
      outside _ hv (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw))
  rw [← d.shift_pairing (weilReciprocity_of_isAlgClosed K F) A r hr divr
    (fun v _ => v.isRational_of_isAlgClosed) avoid]
  refine pairing_eq_rootAction_degree_of_disjoint _ (h := h * algebraMap F L r) ?_ hu σ ?_
    B C hB hNorm hdiv (fun w hw => away w (Finset.mem_union_left _ hw))
    (fun w hw => away w (Finset.mem_union_right _ hw))
  · change (h * algebraMap F L r) ^ n = algebraMap F L (d.f₁ * r ^ n)
    rw [mul_pow, hh, map_mul, map_pow]
  · rw [map_mul, hσ, σ.commutes, mul_assoc]

end AlgebraicCurve.WeilDatum
