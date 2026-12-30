/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.Degree.PoleData
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosedCurve
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosed
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Cohomology.WeilDualityAdelicFunctionFieldRiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusEqGenusFF
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.DegreeCanonicalDivisorEq
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegPerfectField
public import Nyll.AlgebraicCurves.Places.Differentials.OrdSubOneLeOrdDiffDPerfectField
public import Nyll.AlgebraicCurves.FunctionFields.Rational.TranscendenceTowerDegreePoleDivisorEqFinrank
public import Nyll.AlgebraicCurves.FunctionFields.Rational.TranscendenceTowerPoleDivisorApply
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowTranscendental
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.TwoMulGenusFFSubTwoEqSeparable
public import Nyll.AlgebraicCurves.Places.Differentials.DifferentialOrder
public import Nyll.AlgebraicCurves.Places.Orders.FinsetSumNegOrdEqFinrank

/-! # Effective correction of dx by twice the pole divisor -/

public section

namespace AlgebraicCurve

theorem sum_ordDiff_D_le_two_mul_genusFF_of_isSeparable
    (k : Type*) [Field k] [IsAlgClosed k] {F : Type*} [Field F] [Algebra k F]
    (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set F)) F)
    (T : Finset (Place k F)) (hT : ∀ P ∈ T, 0 ≤ P.ord x)
    (Tinf : Finset (Place k F)) (hTinf : ∀ P ∈ Tinf, P.ord x < 0) :
    ∑ P ∈ T, P.ordDiff (KaehlerDifferential.D k F x) + ∑ P ∈ Tinf, (-P.ord x - 1) ≤
      2 * (genusFF k F : ℤ) - 2 +
        2 * (Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F : ℤ) := by
  classical
  obtain ⟨curve, ft⟩ := curveDataOfPresentation hx hfin
  have : HasCanonicalDivisor (K := k) (F := F) := hasCanonicalDivisor_of_isCurveOver
  have nz := KaehlerDifferential.D_ne_zero_of_transcendental k x hx
  let W := canonicalDivisorOf nz
  let pole (v : Place k F) := max 0 (-v.ord x)
  let total (v : Place k F) := W v + 2 * pole v
  have value (v : Place k F) : W v = v.ordDiff (KaehlerDifferential.D k F x) :=
    (v.ordDiff_eq_ordDifferential_of_perfectField _).symm
  have bound (v : Place k F) (neg : v.ord x < 0) : -v.ord x - 1 ≤ total v := by
    have h := Place.ord_sub_one_le_ordDiff_D_of_perfectField x v nz
    unfold total pole
    rw [value]
    omega
  have positive (v : Place k F) : 0 ≤ total v := by
    rcases lt_or_ge (v.ord x) 0 with neg | reg
    · exact le_trans (by omega) (bound v neg)
    have h : 0 ≤ W v := by
      rw [value, Place.ordDiff_def]
      exact Place.ord_diffCoeff_D_nonneg_of_perfectField x v
        (v.ord_uniformizer) reg
    unfold total pole
    omega
  obtain ⟨S, support, size⟩ := exists_finset_sum_neg_ord_eq_finrank_of_isAlgClosed k x hx hfin
  let U := (T ∪ Tinf) ∪ (W.support ∪ S)
  have sumW : ∑ v ∈ U, W v = 2 * (genusFF k F : ℤ) - 2 := by
    rw [← canonical_degree_genusFF nz, Divisor.degree_sum]
    simp only [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
    exact (Finset.sum_subset (show W.support ⊆ U from
      Finset.subset_union_left.trans Finset.subset_union_right) fun v _ out =>
        Finsupp.notMem_support_iff.mp out).symm
  have sumP : ∑ v ∈ U, pole v =
      (Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F : ℤ) := by
    rw [← size]
    have sub : S ⊆ U := Finset.subset_union_right.trans Finset.subset_union_right
    have trim : ∑ v ∈ S, pole v = ∑ v ∈ U, pole v :=
      Finset.sum_subset sub fun v _ out =>
        max_eq_left (neg_nonpos.mpr (le_of_not_gt (mt (support v).mpr out)))
    rw [← trim]
    exact Finset.sum_congr rfl fun v hv => max_eq_right (neg_nonneg.mpr ((support v).mp hv).le)
  have apart : Disjoint T Tinf := Finset.disjoint_left.mpr fun v h a =>
    (hTinf v a).not_ge (hT v h)
  calc
    _ ≤ (∑ v ∈ T, total v) + ∑ v ∈ Tinf, total v := by
      refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun v hv =>
        bound v (hTinf v hv))
      unfold total pole
      rw [value, max_eq_left (neg_nonpos.mpr (hT v hv)), mul_zero, add_zero]
    _ ≤ ∑ v ∈ U, total v := by
      rw [← Finset.sum_union apart]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun v _ _ => positive v
    _ = _ := by
      unfold total
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sumW, sumP]

end AlgebraicCurve
