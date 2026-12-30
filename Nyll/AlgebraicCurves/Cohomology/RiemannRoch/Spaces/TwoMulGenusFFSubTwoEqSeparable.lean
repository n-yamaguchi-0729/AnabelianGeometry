/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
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
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular
public import Nyll.AlgebraicCurves.Geometry.MapNeZeroTame
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.TwoMulGenusSubTwoEqDegreeCanonical
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.CanonicalDivisorGenusRiemannRoch
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField

/-! # Tame change of canonical degree for adelic genus -/

public section

namespace AlgebraicCurve

theorem canonical_degree_genusFF {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [HasCanonicalDivisor (K := K) (F := F)] {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    Divisor.degree (canonicalDivisorOf hω) = 2 * (genusFF K F : ℤ) - 2 := by
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have rr := riemannRoch_of_essFiniteType (K := K) (F := F) hω
  have h := rr 0
  have hc := rr (canonicalDivisorOf hω)
  rw [map_zero, sub_zero] at h
  rw [sub_self] at hc
  rw [← genus_eq_genusFF_of_essFiniteType]
  omega

theorem curveDataOfPresentation {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {x : F} (tr : Transcendental K x)
    (finite : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    IsCurveOver K F ∧ Algebra.EssFiniteType K F :=
  ⟨isCurveOver_of_transcendental_of_perfectField tr finite,
    essFiniteType_of_transcendental_of_finiteDimensional tr finite⟩

theorem two_mul_genusFF_sub_two_eq_of_isSeparable_of_tame
    {K : Type*} [Field K] [IsAlgClosed K]
    {F : Type*} [Field F] [Algebra K F]
    {F' : Type*} [Field F'] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    (hF : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (htame : ∀ w : Place K F', ((w.ramificationIndex F : ℕ) : K) ≠ 0) :
    2 * (genusFF K F' : ℤ) - 2 =
      (Module.finrank F F' : ℤ) * (2 * (genusFF K F : ℤ) - 2)
        + ∑ᶠ w : Place K F', ((w.ramificationIndex F : ℤ) - 1) := by
  obtain ⟨x, tr, finite⟩ := hF
  obtain ⟨curve, ft⟩ := curveDataOfPresentation tr finite
  obtain ⟨curve', ft'⟩ := curveDataOfPresentation
    ((transcendental_algebraMap_iff (algebraMap F F').injective).mpr tr)
    (finiteDimensional_adjoin_algebraMap x finite)
  have : Algebra.IsIntegral F F' := Algebra.IsIntegral.of_finite _ _
  have : HasCanonicalDivisor (K := K) (F := F) := hasCanonicalDivisor_of_isCurveOver
  have : HasCanonicalDivisor (K := K) (F := F') := hasCanonicalDivisor_of_isCurveOver
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : ∀ w : Place K F', w.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have tame (w : Place K F') : (w.ramificationIndex F : F') ≠ 0 := by
    rw [← map_natCast (algebraMap K F')]
    exact (map_ne_zero_iff _ (algebraMap K F').injective).mpr (htame w)
  have regular := localUnitDerivativeRegular_of_isCurveOver (K := K) (F' := F')
  obtain ⟨ω, nz⟩ := exists_ne (0 : Ω[F⁄K])
  obtain ⟨_, _, _, _⟩ := IsCurveOver.exists_separating_ratFunc_algebra (K := K) (F := F')
  obtain ⟨w⟩ := RationalFunctionField.nonempty_place_of_ratFunc_tower K F'
  have pulled := (tame_map_data (F := F) w (regular w) (tame w) nz).1
  have eq := degree_canonicalDivisorOf_map regular tame nz pulled
  rw [canonical_degree_genusFF, canonical_degree_genusFF] at eq
  simpa only [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one] using eq

end AlgebraicCurve
