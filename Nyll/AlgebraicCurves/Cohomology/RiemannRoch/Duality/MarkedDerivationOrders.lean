/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Differentials.DifferentialOrder
public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.DegreeCanonicalDivisorEq

/-! # The orders of derivations on a marked curve -/

@[expose] public section

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve

attribute [local instance] IsCurveOver.toHasPrincipalDivisors

/-- If the pole order is nonzero in the constant field, preserving the
bound on this function forces the derivation to vanish at the puncture. -/
theorem Place.derivation_uniformizer_vanishes_of_preserved_order
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) (hv : v.IsRational) {t f : F} (ht : v.ord t = 1) (hf : f ≠ 0)
    (hcast : ((v.ord f : ℤ) : K) ≠ 0) (δ : Derivation K F F)
    (hBound : δ f = 0 ∨ v.ord f ≤ v.ord (δ f)) :
    δ t = 0 ∨ 1 ≤ v.ord (δ t) := by
  by_cases hδt : δ t = 0
  · exact Or.inl hδt
  right
  let c := Place.diffCoeff t (D K F f)
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, v.ord_zero] at ht
    exact zero_ne_one ht
  have hResidue : v.evalAt (t * c / f) = ((v.ord f : ℤ) : K) :=
    (v.mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord x ht hf).2
  have hEvalZero : v.evalAt (0 : F) = 0 := by
    simpa only [map_zero] using v.evalAt_algebraMap (0 : K)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_div, hEvalZero] at hResidue
    exact hcast hResidue.symm
  have hLog : v.ord (t * c / f) = 0 :=
    v.ord_eq_zero_of_evalAt_ne_zero hv (hResidue.symm ▸ hcast)
  have hc : v.ord c = v.ord f - 1 := by
    rw [div_eq_mul_inv, v.ord_mul (mul_ne_zero ht0 hc0) (inv_ne_zero hf),
      v.ord_mul ht0 hc0, v.ord_inv, ht] at hLog
    omega
  have hApply : δ f = c * δ t := v.derivation_apply_eq_diffCoeff_D_mul x ht δ f
  have hδf : δ f ≠ 0 := hApply.symm ▸ mul_ne_zero hc0 hδt
  have h := hBound.resolve_left hδf
  rw [hApply, v.ord_mul hc0 hδt, hc] at h
  omega

/-- The degree obstruction for a derivation whose uniformizer values obey
the specified local vanishing divisor. -/
theorem derivation_eq_zero_of_marked_uniformizer_orders
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [HasCanonicalDivisor (K := K) (F := F)]
    (hRR : FunctionFieldRiemannRoch K F) (hConst : ConstantsAreBase K F)
    (E : Divisor K F) (hStable : 0 < Divisor.degree E + 2 * (genus K F : ℤ) - 2)
    (δ : Derivation K F F)
    (hOrder : ∀ v : Place K F, δ v.orderUniformizer ≠ 0 →
      E v ≤ v.ord (δ v.orderUniformizer)) : δ = 0 := by
  by_contra hδ
  have hNonzero : ∃ f : F, δ f ≠ 0 := by
    by_contra h
    apply hδ
    apply Derivation.ext
    intro f
    by_contra hf
    exact h ⟨f, hf⟩
  obtain ⟨f, hf⟩ := hNonzero
  have hω : D K F f ≠ 0 := by
    intro h
    have hz := Derivation.liftKaehlerDifferential_comp_D δ f
    rw [h, map_zero] at hz
    exact hf hz.symm
  obtain ⟨x, -, hfinite, -⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  let : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F := hfinite
  let : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  let a : Fˣ := Units.mk0 (δ f) hf
  let B : Divisor K F :=
    Divisor.principalHom (K := K) (Additive.ofMul a) - canonicalDivisorOf hω - E
  have hEffective (v : Place K F) : 0 ≤ B v := by
    let t := v.orderUniformizer
    have ht : v.ord t = 1 := v.ord_orderUniformizer v.exists_ord_eq_one
    let b := Place.diffCoeff t (D K F f)
    have hValue : δ f = b * δ t := v.derivation_apply_eq_diffCoeff_D_mul x ht δ f
    have hProd : b * δ t ≠ 0 := hValue ▸ hf
    have hb : b ≠ 0 := fun h ↦ hProd (by rw [h, zero_mul])
    have hδt : δ t ≠ 0 := fun h ↦ hProd (by rw [h, mul_zero])
    have hDiff : v.ordDifferential (D K F f) = v.ord b :=
      (v.ordDiff_eq_ordDifferential_of_perfectField (D K F f)).symm.trans
        (v.ordDiff_def (D K F f))
    change 0 ≤ (Divisor.principalHom (K := K) (Additive.ofMul a) - canonicalDivisorOf hω - E) v
    simp only [Finsupp.sub_apply, Divisor.principalHom_apply, canonicalDivisorOf_apply]
    change 0 ≤ v.ord (δ f) - v.ordDifferential (D K F f) - E v
    rw [hValue, v.ord_mul hb hδt, hDiff]
    have h := hOrder v hδt
    change E v ≤ v.ord (δ t) at h
    omega
  have hDegree := Divisor.degree_nonneg_of_nonneg hEffective
  change 0 ≤ Divisor.degree (Divisor.principalHom (K := K) (Additive.ofMul a) -
    canonicalDivisorOf hω - E) at hDegree
  rw [map_sub, map_sub, Divisor.degree_principalHom,
    degree_canonicalDivisor_eq_of_riemannRoch hRR hConst hω] at hDegree
  omega

end AlgebraicCurve
