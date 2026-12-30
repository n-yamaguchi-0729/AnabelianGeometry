/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Curves.NormalRegular
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus

/-! # Smoothness of normal curves over perfect fields -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

theorem smooth_curve_of_normal {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsIntegral X] [IsNormal X] (f : X ⟶ Spec (.of k))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (dim : topologicalKrullDim X = 1) : SmoothOfRelativeDimension 1 f := by
  have : IsCurve k f := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := dim }
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : Smooth f := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← top_le_iff]
    intro x _
    apply InfinitesimalLifting.SmoothAt.formallySmooth_stalkMap f x
    exact (Set.ext_iff.mp (smoothAt_locus_eq_regular_locus k f) x).mpr
      (isRegularLocalRing_stalk_of_isNormal X dim.le x)
  exact smoothOfRelativeDimension_one_of_isCurve k f

end AlgebraicGeometry
