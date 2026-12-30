/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseAlgClosedTranscendental
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncFiniteDimensionalLSpaceZero
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.FunctionFieldRiemannRochAlgClosedTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.EllCanonicalDivisorEqGenus

/-! # The dimension of differentials with prescribed simple poles

Multiplication by a nonzero differential restricts to the required
subspaces. Applying Riemann–Roch at the *negative* pole divisor lets us
compute the dimension directly, without computing the canonical degree.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Restrict a differential frame using only the criterion on its scalar coefficients. -/
def restrictDifferentialFrame [IsCurveOver K F] {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    (U : Submodule K F) (V : Submodule K Ω[F⁄K])
    (test : ∀ c : F, c • ω ∈ V ↔ c ∈ U) : U ≃ₗ[K] V := by
  let e : F ≃ₗ[F] Ω[F⁄K] := LinearEquiv.ofBijective
    ((LinearMap.id : F →ₗ[F] F).smulRight ω)
    ⟨smul_left_injective F hω, (finrank_eq_one_iff_of_ne_zero' ω hω).mp
      IsCurveOver.finrank_kaehler⟩
  refine (e.restrictScalars K).ofSubmodules U V ?_
  ext η
  obtain ⟨c, rfl⟩ := e.surjective η
  constructor
  · rintro ⟨a, ha, eq⟩
    exact (test c).mpr (e.injective eq ▸ ha)
  · exact fun h => ⟨c, (test c).mp h, rfl⟩

namespace PolarFinrank

/-- Reduced divisor supported at the specified poles. -/
def polarDivisor (S : Finset (Place K F)) : Divisor K F :=
  Finsupp.indicator S fun _ _ => 1

open scoped Classical in
theorem polarDivisor_apply (S : Finset (Place K F)) (v : Place K F) :
    polarDivisor S v = if v ∈ S then 1 else 0 := by
  split
  · exact Finsupp.indicator_of_mem ‹v ∈ S› (fun _ _ => (1 : ℤ))
  · exact Finsupp.indicator_of_notMem ‹v ∉ S› (fun _ _ => (1 : ℤ))

theorem polarDivisor_as_sum (S : Finset (Place K F)) :
    polarDivisor S = ∑ v ∈ S, Finsupp.single v (1 : ℤ) := by
  classical
  ext v
  rw [polarDivisor_apply, sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq]

/-- A constant satisfying a strict vanishing condition at one place is zero. -/
theorem vanishing_space (hC : ConstantsAreBase K F) {D : Divisor K F}
    (nonpos : D ≤ 0) {v : Place K F} (strict : D v < 0) : LSpace D = ⊥ := by
  refine eq_bot_iff.mpr fun f hf => ?_
  have constant := lSpace_mono nonpos hf
  rw [show LSpace (0 : Divisor K F) = _ from hC] at constant
  obtain ⟨a, rfl⟩ := constant
  rw [Submodule.mem_bot]
  by_contra hn
  have bound := (mem_lSpace_iff_ord.mp hf).resolve_left hn v
  change -D v ≤ v.ord (algebraMap K F a) at bound
  rw [v.ord_algebraMap] at bound
  exact (not_le.mpr (neg_pos.mpr strict)) bound

theorem lSpace_neg_polarDivisor_eq_bot (hC : ConstantsAreBase K F) (S : Finset (Place K F))
    (hS : S.Nonempty) : LSpace (-polarDivisor S) = ⊥ := by
  obtain ⟨v, hv⟩ := hS
  refine vanishing_space (v := v) hC ?_ ?_
  · intro w
    change (-polarDivisor S) w ≤ 0
    rw [neg_apply, neg_nonpos, polarDivisor_apply]
    split
    · exact zero_le_one
    · exact le_rfl
  · rw [neg_apply, polarDivisor_apply, ite_eq_left hv]
    exact neg_neg_of_pos zero_lt_one

theorem degree_polarDivisor [IsCurveOver K F] [IsAlgClosed K] (S : Finset (Place K F)) :
    Divisor.degree (polarDivisor S) = S.card := by
  rw [polarDivisor_as_sum, map_sum]
  calc
    _ = ∑ _v ∈ S, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have : Module.Finite K v.ResidueField := IsCurveOver.finite_residueField v
      rw [Divisor.degree_single, v.deg_eq_one_of_isAlgClosed_of_finite, Nat.cast_one, one_mul]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

section Comparison

variable [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
  [∀ v : Place K F, v.DCoordGenerates]

theorem isRegularAt_smul_iff {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) {h : F} (hh : h ≠ 0) (v : Place K F) :
    v.IsRegularAt (h • ω₀) ↔ 0 ≤ v.ord h + canonicalDivisorOf hω₀ v := by
  change (∃ f ∈ v.toValuationSubring, h • ω₀ = f • v.dCoord) ↔ _
  rw [← v.mem_regularFormImage, v.regularFormImage_iff_order, canonicalDivisorOf_apply,
    v.ordDifferential_smul hh (v.differentialCoeff_ne_zero hω₀)]

theorem hasSimplePoleAt_smul_iff {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) {h : F} (hh : h ≠ 0) (v : Place K F) :
    v.HasSimplePoleAt (h • ω₀) ↔ -1 ≤ v.ord h + canonicalDivisorOf hω₀ v := by
  rw [v.simple_iff, ← mul_smul, v.regularFormImage_iff_order,
    v.ordDifferential_smul (mul_ne_zero v.uniformizer_ne_zero hh) (v.differentialCoeff_ne_zero hω₀),
    canonicalDivisorOf_apply, v.ord_mul v.uniformizer_ne_zero hh, v.ord_uniformizer]
  omega

theorem smul_mem_polarDifferentials_iff (S : Finset (Place K F)) {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0)
    (h : F) :
    h • ω₀ ∈ polarDifferentials K F (S : Set (Place K F)) ↔
      h ∈ LSpace (canonicalDivisorOf hω₀ + polarDivisor S) := by
  by_cases zero : h = 0
  · rw [zero, zero_smul]
    exact iff_of_true (zero_mem _) (zero_mem _)
  rw [mem_polarDifferentials_iff, mem_lSpace_iff_ord, or_iff_right zero]
  apply forall_congr'
  intro v
  rw [Finset.mem_coe, add_apply, polarDivisor_apply,
    hasSimplePoleAt_smul_iff hω₀ zero, isRegularAt_smul_iff hω₀ zero]
  by_cases hv : v ∈ S
  · simp only [hv, ite_true, not_true_eq_false, false_implies, true_implies, true_and]
    omega
  · simp only [hv, ite_false, not_false_eq_true, false_implies, true_implies, and_true]
    omega

/-- Identify the Riemann–Roch space with differentials having at most the prescribed poles. -/
def lSpaceEquivPolar (S : Finset (Place K F)) {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) :
    LSpace (canonicalDivisorOf hω₀ + polarDivisor S) ≃ₗ[K]
      polarDifferentials K F (S : Set (Place K F)) :=
  restrictDifferentialFrame hω₀ _ _ (smul_mem_polarDifferentials_iff S hω₀)

theorem ell_canonical_add_polarDivisor [IsAlgClosed K] (hRR : FunctionFieldRiemannRoch K F)
    (hC : ConstantsAreBase K F) {ω₀ : Ω[F⁄K]} (hω₀ : ω₀ ≠ 0) (S : Finset (Place K F))
    (hS : S.Nonempty) :
    ell (canonicalDivisorOf hω₀ + polarDivisor S) = genus K F + S.card - 1 := by
  have rr := hRR hω₀ (-polarDivisor S)
  have card := Finset.card_pos.mpr hS
  have vanishes : ell (-polarDivisor S) = 0 := by
    rw [ell, lSpace_neg_polarDivisor_eq_bot hC S hS, finrank_bot]
  dsimp only at rr
  rw [vanishes, sub_neg_eq_add, map_neg, degree_polarDivisor] at rr
  omega

end Comparison

theorem rr_of_curve [IsAlgClosed K] [Algebra.EssFiniteType K F] [IsCurveOver K F] :
    FunctionFieldRiemannRoch K F ∧ ConstantsAreBase K F := by
  obtain ⟨t, ht, fin, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  exact ⟨functionFieldRiemannRoch_of_isAlgClosed_of_transcendental ht fin,
    constantsAreBase_of_isAlgClosed_of_transcendental t ht⟩

/-- Comparison valid even for an empty pole set. -/
theorem rank_formula [IsAlgClosed K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [HasCanonicalDivisor (K := K) (F := F)] (S : Finset (Place K F)) :
    Module.Finite K ↥(polarDifferentials K F (S : Set (Place K F))) ∧
    Module.finrank K ↥(polarDifferentials K F (S : Set (Place K F))) =
      if S.Nonempty then genus K F + S.card - 1 else genus K F := by
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨rr, constants⟩ := rr_of_curve (K := K) (F := F)
  obtain ⟨ω, nz⟩ := exists_ne (0 : Ω[F⁄K])
  have := RationalFunctionField.finiteDimensional_lSpace_zero_of_constantsAreBase K F constants
  have fin := finiteDimensional_lSpace (canonicalDivisorOf nz + polarDivisor S)
  let e := lSpaceEquivPolar S nz
  refine ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans ?_⟩
  change ell (canonicalDivisorOf nz + polarDivisor S) = _
  split
  · exact ell_canonical_add_polarDivisor rr constants nz S ‹S.Nonempty›
  · rw [Finset.not_nonempty_iff_eq_empty.mp ‹¬ S.Nonempty›, polarDivisor_as_sum,
      Finset.sum_empty, add_zero]
    exact_mod_cast ell_canonicalDivisor_eq_genus_of_riemannRoch rr constants nz

end PolarFinrank

theorem finite_and_finrank_polarDifferentials_eq
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    (S : Finset (AlgebraicCurve.Place K F)) (hS : S.Nonempty) :
    Module.Finite K ↥(AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K F))) ∧
      Module.finrank K ↥(AlgebraicCurve.polarDifferentials K F (S : Set (AlgebraicCurve.Place K
        F))) =
        AlgebraicCurve.genus K F + S.card - 1 := by
  simpa only [ite_eq_left hS] using PolarFinrank.rank_formula S

end AlgebraicCurve

end
