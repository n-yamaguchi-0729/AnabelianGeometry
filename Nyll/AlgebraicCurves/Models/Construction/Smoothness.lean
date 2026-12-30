/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Polynomial.EverywhereUnramifiedDegree

public import Nyll.AlgebraicCurves.Models.Construction.NormalCurve
public import Nyll.AlgebraicCurves.Models.Charts.ChartAlgebra
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Nyll.SchemeTheory.FunctionFields.AffineFunctionFieldNaturality
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! # Smooth charts from normalization of the affine line -/

@[expose] public section

open CategoryTheory AlgebraicGeometry IntermediateField Algebra

universe u

namespace AlgebraicCurve.CurveModel

scoped instance isStandardSmoothOfRelativeDimension_polynomial (R : Type u) [CommRing R] :
    IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) := by
  have : IsStandardSmoothOfRelativeDimension 1 R (MvPolynomial Unit R) := by
    simpa only [Nat.card_unique] using IsStandardSmoothOfRelativeDimension.mvPolynomial R Unit
  exact IsStandardSmoothOfRelativeDimension.of_algEquiv (n := 1)
    (MvPolynomial.uniqueAlgEquiv R Unit)

variable (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L]

theorem smoothOfRelativeDimension_one_Spec_polynomial :
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) :=
  (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr inferInstance))

instance chartRing_finitePresentation (s : L) [Algebra.FiniteType K (chartRing K ({s} : Set L))] :
    Algebra.FinitePresentation K (chartRing K ({s} : Set L)) :=
  (Algebra.FinitePresentation.of_finiteType (R := K)).mp inferInstance

theorem smooth_chart_of_normal [PerfectField K] (s : L) (hs : Transcendental K s)
    [IsIntegrallyClosed (chartRing K ({s} : Set L))]
    [Module.Finite (Algebra.adjoin K ({s} : Set L)) (chartRing K ({s} : Set L))]
    [Algebra.FiniteType K (chartRing K ({s} : Set L))] :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({s} : Set L))))) := by
  let A := Algebra.adjoin K ({s} : Set L)
  let B := chartRing K ({s} : Set L)
  let π := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have inj : Function.Injective (algebraMap A B) :=
    Subalgebra.inclusion_injective (adjoin_le_chartRing K ({s} : Set L))
  have : IsDominant π := ⟨Scheme.Hom.affineSpecMap_denseRange_of_injective _ inj⟩
  have : IsFinite π := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Surjective π := surjective_of_isDominant_of_isClosed_range π π.isClosedMap.isClosed_range
  have : IsNormal (Spec (.of B)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed B)
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K B))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  apply smooth_curve_of_normal
  refine (topologicalKrullDim_eq_of_isIntegralHom_of_surjective π).trans ?_
  change topologicalKrullDim (PrimeSpectrum A) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← ringKrullDim_eq_of_ringEquiv (Polynomial.adjoinSingletonEquiv K hs).toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

theorem smoothOfRelativeDimension_one_Spec_chartRing [CharZero K]
    (s : L) [FiniteDimensional K⟮s⟯ L] (hs : Transcendental K s) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K (chartRing K ({s} : Set L))))) :=
  smooth_chart_of_normal K s hs

end AlgebraicCurve.CurveModel
