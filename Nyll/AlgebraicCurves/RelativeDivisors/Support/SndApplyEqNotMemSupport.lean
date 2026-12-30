/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.RelativeSectionTwist
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapData
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.FunctionFields.InfiniteSetOfIsClosedSingleton
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn

/-! # Avoiding the finite support inside a curve fibre -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RelEffCartierDiv

theorem exists_snd_apply_eq_and_notMem_support
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIrreducible c]
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) {d : ℕ} (D : RelEffCartierDiv c d t) (x :
      T) :
    ∃ y : ↥(pullback c t), (pullback.snd c t).base y = x ∧ y ∉ D.I.support := by
  let q := pullback.snd c t
  let π := q.fiberToSpecResidueField x
  have smooth : SmoothOfRelativeDimension 1 π := by
    change SmoothOfRelativeDimension 1 (pullback.snd q (T.fromSpecResidueField x))
    infer_instance
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have : IsReduced (q.fiber x) := isReduced_of_smooth_of_isAffine π
  have : IsIntegral (q.fiber x) := isIntegral_of_irreducibleSpace_of_isReduced _
  have closed := @AlgebraicCurve.infinite_setOf_isClosed_singleton _ _ _ π inferInstance smooth
  have finite : ((q.fiberι x) ⁻¹' D.fibreSupport x).Finite :=
    (D.finite_fibreSupport x).preimage (q.fiberι x).isEmbedding.injective.injOn
  obtain ⟨z, _, avoid⟩ := closed.exists_notMem_finite finite
  have lies : q (q.fiberι x z) = x := by
    change q.fiberι x z ∈ q ⁻¹' ({x} : Set T)
    rw [← Scheme.Hom.range_fiberι]
    exact Set.mem_range_self z
  exact ⟨q.fiberι x z, lies, fun hz => avoid ⟨hz, lies⟩⟩

end AlgebraicGeometry.RelEffCartierDiv
