/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenericFibreGenus
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FiniteProperCurveIsomorphisms
public import Nyll.SchemeTheory.Morphisms.MarkedIsomorphismFiniteTargets

/-! # Exclusion of the generic point as an auxiliary mark in genus at least two -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits

namespace AnabelianGeometry.WeightFiltration

/-- A rational mark cannot map to the generic point of a proper target of
genus at least two, even after taking the algebraic closure of that point. -/
theorem not_markedIsomorphismAt_generic_target
    (E K : Type) [Field E] [Field K] [CharZero K] [Algebra E K] [Algebra.Transcendental E K]
    {C D : Scheme} [IsIntegral D] (c : C ⟶ Spec (.of E)) (d : D ⟶ Spec (.of E))
    [IsProper d] [SmoothOfRelativeDimension 1 d] [GeometricallyIntegral d]
    (hg : 2 ≤ geometricGenus E d) (m : Spec (.of E) ⟶ C) (hm : m ≫ c = 𝟙 _)
    (y : Spec (.of K) ⟶ D) [Mono y] :
    let s := Spec.algebraMap E (AlgebraicClosure K)
    let a := Spec.algebraMap K (AlgebraicClosure K)
    ¬ MarkedIsomorphismAt c d s (s ≫ m) (a ≫ y) := by
  intro s a
  have : SmoothOfRelativeDimension 1 (pullback.fst s d) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback s d).flip inferInstance
  have : IsIntegral (pullback s d : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.fst s d)
  apply MarkedIsomorphismAt.not_of_transcendental_target E K c d m hm y
  apply finite_properCurveIso_of_two_le_geometricGenus (pullback.fst s d) (pullback.fst s c)
  exact hg.trans_eq (geometricGenus_pullback_fst_of_isAlgClosed E (AlgebraicClosure K) d).symm

end AnabelianGeometry.WeightFiltration
