/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil

/-! # Local images of the bounded residue functional -/

public section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K F, v.DCoordGenerates]
/-- Increasing a bound past the differential order at one place puts the
whole trace image in the image of the restricted functional. -/
theorem exists_bounded_adele_of_trace {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    {D : Divisor K F} {v : Place K F} (h : canonicalDivisorOf hω v < D v)
    (x : v.ResidueField) :
    ∃ α : adeleSpace K F, α.val ∈ adeleBdd D ∧
      weilOfKaehler K F hω α = Algebra.trace K v.ResidueField x := by
  classical
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x
  let t := v.uniformizer * v.differentialCoeff ω
  have nt : t ≠ 0 := mul_ne_zero v.uniformizer_ne_zero (v.differentialCoeff_ne_zero hω)
  let a := (c : F) * t⁻¹
  refine ⟨adeleSingle v a, single_mem_adeleBdd v a D ?_, ?_⟩
  · have ht : v.ord t ≤ D v := by
      rw [canonicalDivisorOf_apply, Place.ordDifferential] at h
      unfold t
      rw [v.ord_mul v.uniformizer_ne_zero (v.differentialCoeff_ne_zero hω), v.ord_uniformizer]
      omega
    change v.adicValuation ((c : F) * t⁻¹) ≤ _
    rw [map_mul]
    calc
      _ ≤ 1 * v.adicValuation t⁻¹ :=
        mul_le_mul_of_nonneg_right (v.mem_iff_adicValuation_le_one.mp c.property) zero_le
      _ ≤ _ := by
        rw [one_mul, v.adicValuation_eq_exp_neg_ord (inv_ne_zero nt), v.ord_inv, neg_neg]
        exact WithZero.exp_le_exp.mpr ht
  · have normalize : v.uniformizer * (a * v.differentialCoeff ω) = (c : F) := by
      calc
        _ = (c : F) * (t⁻¹ * t) := by unfold a t; ring
        _ = _ := by rw [inv_mul_cancel₀ nt, mul_one]
    have mem : v.uniformizer * (a * v.differentialCoeff ω) ∈ v.toValuationSubring :=
      by rw [normalize]; exact c.property
    rw [weilOfKaehler_apply, adeleSingle_coe]
    refine (finsum_eq_single _ v ?_).trans ?_
    · intro w hw
      unfold kaehlerResidueTerm
      erw [Pi.single_eq_of_ne hw, zero_mul, map_zero, map_zero]
    · rw [kaehlerResidueTerm, Pi.single_eq_same, v.localResidue_simplePole _ mem]
      exact congrArg (Algebra.trace K v.ResidueField)
        (congrArg (IsLocalRing.residue _) (Subtype.ext normalize))

/-- The obstruction is local even if other residue extensions are inseparable. -/
theorem trace_residueField_eq_zero_of_weilOfKaehler_mem {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    {D : Divisor K F} (hD : weilOfKaehler K F hω ∈ omegaSpace D)
    {v : Place K F} (h : canonicalDivisorOf hω v < D v) :
    Algebra.trace K v.ResidueField = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨α, bounded, value⟩ := exists_bounded_adele_of_trace hω h x
  exact value.symm.trans (omegaSpace_vanishBdd hD bounded)

variable [HasSeparableResidue K F]

theorem weilOfKaehler_omegaSpace_le_canonical {ω : Ω[F⁄K]} (hω : ω ≠ 0)
    {D : Divisor K F} (hD : weilOfKaehler K F hω ∈ omegaSpace D) :
    D ≤ canonicalDivisorOf hω :=
  fun v => le_of_not_gt fun h => HasSeparableResidue.trace_ne_zero v
    (trace_residueField_eq_zero_of_weilOfKaehler_mem hω hD h)

/-- The zero functional admits every bound, contradicting maximality as
soon as there is a place at which to increase the bound. -/
theorem weilOfKaehler_ne_zero_and_maximal [Nonempty (Place K F)]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    weilOfKaehler K F hω ≠ 0 ∧
      ∀ D : Divisor K F, weilOfKaehler K F hω ∈ omegaSpace D → D ≤ canonicalDivisorOf hω := by
  refine ⟨?_, fun _ => weilOfKaehler_omegaSpace_le_canonical hω⟩
  intro zero
  obtain ⟨v⟩ := ‹Nonempty (Place K F)›
  let D := Finsupp.single v (canonicalDivisorOf hω v + 1)
  have mem : weilOfKaehler K F hω ∈ omegaSpace D := by rw [zero]; exact (omegaSpace D).zero_mem
  have bad := weilOfKaehler_omegaSpace_le_canonical hω mem v
  unfold D at bad
  rw [Finsupp.single_eq_same] at bad
  omega

end AlgebraicCurve
