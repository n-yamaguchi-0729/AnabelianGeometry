/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.RigidifiedBundleFibrewiseAlgebraicEquivalencePullbackOpenCover
import Nyll.SchemeTheory.LocalGeometry.Points

/-! # Geometric descent along finite faithfully flat extensions -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

open AlgebraicGeometry.SmoothProperCurve

theorem fibrewiseAlgEquivZero_of_pullback_finite_faithfullyFlat
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R'] [Module.FaithfullyFlat R R']
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t)
    (h : FibrewiseAlgEquivZero (M.pullbackAlong
        ⟨pullback.fst t (specMap R R'), pullback.condition⟩)) :
    FibrewiseAlgEquivZero M := by
  have : IsFinite (specMap R R') := by
    apply (IsFinite.SpecMap_iff _).mpr
    exact RingHom.finite_algebraMap.mpr inferInstance
  have : Surjective (specMap R R') :=
    ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := R')⟩
  intro k _ _ s
  obtain ⟨x, hx⟩ := exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed
    (specMap R R') (s ≫ t)
  let f : SchemeHomOver (pullback.snd t (specMap R R') ≫ specMap R R') t :=
    ⟨pullback.fst t (specMap R R'), pullback.condition⟩
  have test := descendFibreTest (M := M) f h (pullback.lift s x hx.symm)
  dsimp only [f] at test
  rw [pullback.lift_fst] at test
  exact test

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
