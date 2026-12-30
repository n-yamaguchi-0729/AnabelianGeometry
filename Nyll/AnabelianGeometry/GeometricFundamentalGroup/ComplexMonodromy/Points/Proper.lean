/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Points.Line
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.AlgebraicFunctions.RootBound

/-!
# Properness of the parameter map

For each coordinate an integral equation bounds its norm over any
compact subset of the parameter line. Apply compactness of the product.
-/

@[expose] public section

namespace AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point

open Polynomial Topology Metric

variable {K B : Type*} [Field K] [CommRing B] [Algebra K ℂ] [Algebra K B] [Algebra K[X] B]
  [IsScalarTower K K[X] B] [Algebra.IsIntegral K[X] B]

/-- An integral morphism to the affine line gives a proper map of
complex points in the usual topology. -/
theorem isProperMap_parameter : IsProperMap (parameter : Point K B → ℂ) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_parameter, ?_⟩
  intro t ht
  have hc (b : B) : ∃ C : ℝ, ∀ x : Point K B, x.parameter ∈ t → ‖x.hom b‖ ≤ C := by
    obtain ⟨P, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := K[X]) b
    obtain ⟨C, hC⟩ := exists_uniform_root_bound ht hm
    exact ⟨C, fun x hx => hC _ hx _ (x.eval₂_eq_zero hp)⟩
  choose C hC using hc
  let s := {y : B → ℂ | ∀ b, y b ∈ closedBall 0 (C b)}
  have hs : IsCompact s := isCompact_pi_infinite fun b => isCompact_closedBall _ _
  refine (isClosedEmbedding_coordinates.isCompact_preimage hs).of_isClosed_subset
    (ht.isClosed.preimage continuous_parameter) ?_
  intro x hx b
  exact mem_closedBall_zero_iff.mpr (hC b x hx)

/-- For a faithful integral algebra the parameter map presents the line
as a quotient of the space of points. -/
theorem isQuotientMap_parameter [IsDomain B] (hi : Function.Injective (algebraMap K[X] B)) :
    IsQuotientMap (parameter : Point K B → ℂ) :=
  isProperMap_parameter.isClosedMap.isQuotientMap continuous_parameter
    (parameter_surjective hi)

end AnabelianGeometry.GeometricFundamentalGroup.ComplexMonodromy.Point
