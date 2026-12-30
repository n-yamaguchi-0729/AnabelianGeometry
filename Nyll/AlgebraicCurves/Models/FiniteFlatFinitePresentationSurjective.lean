/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.Models.Points.InfinitePlace
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.FlatFinrankEqFinite
public import Nyll.SchemeTheory.LocalGeometry.SmoothStalks

import StacksFrontier.AlgebraicGeometry.Curves.FlatMorphism
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # Finite flat maps of models from restriction of places -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicCurve.CurveModel

universe u v

private theorem modelCurve {k : Type u} [Field k] {F : Type v} [Field F] [Algebra k F]
    (M : CurveModel k F) : IsCurve k M.toBase where
  toIsIntegral := inferInstance
  topologicalKrullDim_eq_one := topologicalKrullDim_eq_of_smoothOfRelativeDimension M.toBase 1

theorem finite_flat_surjective_of_pointEquivPlace_comp_eq_restrictAlong
    {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type v} [Field F] [Algebra k F] [HasPrincipalDivisors k F] {F' : Type v} [Field F']
      [Algebra k F'] [HasPrincipalDivisors k F']
    (M : CurveModel k F) (M' : CurveModel k F')
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral)
    (g : M'.C ⟶ M.C) (hg : g ≫ M.toBase = M'.toBase)
    (hgφ : ∀ x' : {q : Spec (CommRingCat.of k) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _},
      M.pointEquivPlace ⟨x'.val ≫ g,
        by rw [Category.assoc, hg]; exact x'.property⟩ =
          (M'.pointEquivPlace x').restrictAlong φ hφ) :
    IsFinite g ∧ Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower k F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  have image (w : Place k F') : (M.placeEquiv.symm (w.restrict F)).val ∈ Set.range g := by
    obtain ⟨p, rfl⟩ := M'.pointEquivPlace.surjective w
    let q := (⟨p.val ≫ g, by rw [Category.assoc, hg, p.property]⟩ :
      {f : Spec (CommRingCat.of k) ⟶ M.C // f ≫ M.toBase = 𝟙 _})
    have eq : M.placeEquiv (pointEquivClosedPoint M.toBase q) =
        (M'.pointEquivPlace p).restrict F := hgφ p
    rw [← eq, Equiv.symm_apply_apply]
    exact ⟨p.val (IsLocalRing.closedPoint k), (Scheme.Hom.comp_apply p.val g _).symm⟩
  have : Infinite (Place k F') := M'.infinite_place
  obtain ⟨w⟩ := M'.nonempty_place
  obtain ⟨v, different⟩ := (Place.restrict_fiber_finite (F' := F') (w.restrict F)).exists_notMem
  have range : (Set.range g).Nontrivial :=
    ⟨_, image v, _, image w, fun eq => different (M.placeEquiv.symm.injective (Subtype.ext eq))⟩
  have varies : ¬ ∃ y, ∀ x, g.base x = y := by
    rintro ⟨y, constant⟩
    refine (Set.not_nontrivial_iff.mpr ?_) range
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact (constant a).trans (constant b).symm
  have : IsCurve k M'.toBase := modelCurve M'
  have : IsCurve k M.toBase := modelCurve M
  have finite : IsFinite g := isFinite_of_not_constant k M'.toBase M.toBase g hg varies
  have : IsDominant g := isDominant_of_not_constant k M'.toBase M.toBase g varies
  have : IsLocallyNoetherian M.C := LocallyOfFiniteType.isLocallyNoetherian M.toBase
  refine ⟨finite, (AlgebraicGeometry.Flat.iff_flat_stalkMap g).mpr ?_,
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance,
    surjective_of_isDominant_of_isClosed_range g g.isClosedMap.isClosed_range⟩
  have : Smooth M.toBase := SmoothOfRelativeDimension.smooth 1 M.toBase
  have : IsNormal M.C := isNormal_of_isRegular M.C (isRegular_of_smooth_over_field M.toBase)
  exact isFlat_of_nonconstant_of_isNormal M'.toBase M.toBase g hg range

end AlgebraicCurve.CurveModel
