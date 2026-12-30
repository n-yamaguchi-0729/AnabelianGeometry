/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.IsSeparatedPicardRepresentabilityAlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.SurjectivePoincarePullbackIsoTwistModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversal
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataIsAffineOpenLePreimage
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.InvertibleTwistModulePullbackIso
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.RelativeDivisorAlgebraicEquivalenceTwistModuleFibre
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalProper
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.IsUniversalGeometricallyConnected
public import Nyll.SchemeTheory.Morphisms.GeometricallyConnectedDescent
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf

import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Basic

/-! # Descent from the universal effective divisor -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian AlgebraicCurve

theorem proper_connected_of_cover {X Y S : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S}
    [IsSeparated x] [LocallyOfFiniteType x] (a : SchemeHomOver y x)
    (surj : Surjective a.val) (proper : IsProper y) (connected : GeometricallyConnected y) :
    IsProper x ∧ GeometricallyConnected x := by
  have : GeometricallyConnected (a.val ≫ x) := a.property.symm ▸ connected
  exact ⟨isProper_of_isProper_of_surjective a.val x y a.property,
    GeometricallyConnected.of_comp_of_surjective a.val x⟩

theorem isProper_and_geometricallyConnected_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (g : ℕ)
    (hg : ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    [LocallyOfFiniteType D.toBase] :
    IsProper D.toBase ∧ GeometricallyConnected D.toBase := by
  have : IsSeparated D.toBase :=
    isSeparated_of_representsRelSubPic_algEquivZeroCut_of_finiteMapData R c ε h𝔉 D h
  have : GeometricallyConnected c := GeometricallyIrreducible.geometricallyConnected c
  obtain ⟨F, _⟩ := h𝔉 g
  obtain ⟨Y, y, E, universal⟩ :=
    RelEffCartierDiv.exists_isUniversal c F.exists_isAffineOpen_le_preimage_of_finset g
  obtain ⟨inv, rigid⟩ := RelEffCartierDiv.isInvertible_twistModule_and_nonempty_pullback_iso c ε E
  let M : RigidifiedLineBundle c ε y := ⟨E.twistModule c ε, inv, rigid⟩
  have mem : FibrewiseAlgEquivZero M :=
    fun k _ _ s => RelEffCartierDiv.isAlgEquivZero_twistModule_fibre c ε E k s
  refine proper_connected_of_cover (h.classify y M mem) ?_ universal.isProper
    universal.geometricallyConnected
  exact surjective_of_poincare_pullbackAlong_iso_twistModule R c ε h𝔉 g hg D h universal
    _ (h.classify y M mem).property (h.classify_spec y M mem)

end AlgebraicGeometry.RelPicard

end
