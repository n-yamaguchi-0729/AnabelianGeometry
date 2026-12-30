/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.GaloisCovers
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.FundamentalGroup.OpenImmersionTransfer
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.OpenChart.Curve
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-!
# Finite generation of the étale fundamental group of a smooth curve

It suffices to pass to one nonempty open of the curve and to bound the
deck groups of all finite étale Galois covers of one punctured affine
line. The argument uses only an embedding of the ground field into ℂ.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory Polynomial
open ProCGroups.FiniteGeneration

universe u

variable {K Ω : Type u} [Field K] [IsAlgClosed K] [Algebra K ℂ] [Field Ω] [IsSepClosed Ω]

/-- Removing finitely many points from the affine line leaves a
fundamental group of bounded topological generator number. -/
theorem topologicallyGeneratedByAtMost_puncturedLine (r : K[X]) (hr : r ≠ 0) :
    let S := Localization.Away r
    let : IsDomain S := IsLocalization.Away.isDomain S hr
    ∀ x : Spec (.of Ω) ⟶ Spec (.of S),
      TopologicallyGeneratedByAtMost ((4 ^ (r.rootSet ℂ).ncard) ^ 2) (Aut (fiber x)) := by
  intro S hDom x
  exact topologicallyGeneratedByAtMost_fundamentalGroup_of_galoisCovers x
    (exists_generators_aut_of_puncturedLine r hr)

/-- A smooth connected curve over an algebraically closed subfield
of ℂ has topologically finitely generated étale fundamental group. -/
theorem topologicallyFinitelyGenerated_smoothCurve
    {X : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ Spec (.of K))
    [SmoothOfRelativeDimension 1 f] (x : Spec (.of Ω) ⟶ X) :
    TopologicallyFinitelyGenerated (Aut (fiber x)) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : AlgebraicGeometry.IsIntegral X := isIntegral_of_smooth_of_preconnectedSpace f
  have : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral f
  obtain ⟨r, hr, U, hU, j, hj, q, hq⟩ := exists_finiteEtale_openChart f
  have : IsDomain (Localization.Away r) := IsLocalization.Away.isDomain _ hr
  exact topologicallyFinitelyGenerated_fundamentalGroup_of_open_finiteEtale j q x
    (exists_generators_aut_of_puncturedLine r hr)

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy
