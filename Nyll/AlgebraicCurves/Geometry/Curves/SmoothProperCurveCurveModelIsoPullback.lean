/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveCurveModelIsoFunctionFieldGermEq

/-! # Models of fibres over arbitrary fields -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicCurve

universe u

namespace AlgebraicGeometry.SmoothProperCurve

theorem exists_curveModel_iso_pullback_of_field
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (k : Type u) [Field k]
    (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : IsCurveOver k L) (_ :
        Algebra.EssFiniteType k L)
      (M : CurveModel k L) (e : M.C ≅ pullback c s), e.hom ≫ pullback.snd c s = M.toBase := by
  let A := (baseToFunctionField (pullback.snd c s)).toAlgebra
  obtain ⟨curve, finite, M, e, base, -⟩ :=
    exists_curveModel_iso_with_germs k (pullback c s) (pullback.snd c s)
  exact ⟨(pullback c s).functionField, inferInstance, A, curve, finite, M, e, base⟩

theorem exists_curveModel_iso_pullback_of_perfectField
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (k : Type u) [Field k] [PerfectField k]
    (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : IsCurveOver k L) (_ :
        Algebra.EssFiniteType k L)
      (M : CurveModel k L) (e : M.C ≅ pullback c s), e.hom ≫ pullback.snd c s = M.toBase :=
  exists_curveModel_iso_pullback_of_field R c k s

theorem exists_curveModel_iso_pullback_of_isAlgClosed
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : IsCurveOver k L) (_ :
        Algebra.EssFiniteType k L)
      (M : CurveModel k L) (e : M.C ≅ pullback c s), e.hom ≫ pullback.snd c s = M.toBase :=
  exists_curveModel_iso_pullback_of_field R c k s

end AlgebraicGeometry.SmoothProperCurve
