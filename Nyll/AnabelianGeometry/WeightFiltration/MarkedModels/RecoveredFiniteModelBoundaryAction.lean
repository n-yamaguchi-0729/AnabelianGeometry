module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelBoundaryLabels
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.BoundaryModelTransport

/-!
# The descended map realizes the original geometric place equivalence

The projective map on the scalar-extended coordinates is the map on the
actual original places, so the original boundary indexing is retained.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ProjectiveLine AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k E κ : Type) [Field k] [Field E] [Field κ] [Infinite κ]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    {X Y : Scheme} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    (s t : Finset (Projectivization E (E × E)))
    (Js : pullback (specMap k E) f ≅ (rationalConfigurationOpen s : Scheme))
    (Jt : pullback (specMap k E) g ≅ (rationalConfigurationOpen t : Scheme))
    (hJs : Js.hom ≫ ((rationalConfigurationOpen s).ι ≫ π E 1) = pullback.fst (specMap k E) f)
    (hJt : Jt.hom ≫ ((rationalConfigurationOpen t).ι ≫ π E 1) = pullback.fst (specMap k E) g)

local notation "P" => projectiveLineRatFuncModel κ
local notation "j₁" => finiteRationalModelBoundaryChart k E κ f s Js hJs
local notation "j₂" => finiteRationalModelBoundaryChart k E κ g t Jt hJt
local notation "l₁" => finiteRationalModelBoundaryLabels k E κ f s Js hJs
local notation "l₂" => finiteRationalModelBoundaryLabels k E κ g t Jt hJt

/-- The genuine map of places induced by the recovered geometric isomorphism
is the prescribed original geometric boundary correspondence. -/
theorem finiteRationalModelBoundaryMatching_eq_of_projective_reconstruction
    (I : pullback (specMap k κ) f ≅ pullback (specMap k κ) g)
    (K : (κ × κ) ≃ₗ[κ] (κ × κ)) (hI : I.hom ≫ j₂ = j₁ ≫ (pairLinearCoordinateIso K).hom)
    (τ : (P).openBoundaryPlaces j₁ ≃ (P).openBoundaryPlaces j₂)
    (σ : s ≃ t) (hlabels : ∀ v, τ (l₁ v) = l₂ (σ v))
    (hK : ∀ v : s, projectiveLinearEquiv K (projectiveFieldMap (algebraMap E κ) v.val) =
      projectiveFieldMap (algebraMap E κ) (σ v).val) :
    boundaryPlaceEquivOfModelIso P P j₁ j₂ (pairLinearCoordinateIso K) I hI = τ := by
  apply Equiv.ext
  intro v
  obtain ⟨a, rfl⟩ := (l₁).surjective v
  rw [hlabels a]
  apply Subtype.ext
  apply (P).placeEquiv.symm.injective
  apply Subtype.ext
  have hx := finiteRationalModelBoundaryLabels_center k E κ f s Js hJs a
  have hy := finiteRationalModelBoundaryLabels_center k E κ g t Jt hJt (σ a)
  have hpoint : (pairLinearCoordinateIso K).hom
        (projectiveRationalPoint (projectiveFieldMap (algebraMap E κ) a.val)) =
      projectiveRationalPoint (projectiveFieldMap (algebraMap E κ) (σ a).val) := by
    rw [pairLinearCoordinateIso_projectiveRationalPoint, hK a]
  exact (boundaryPlaceEquivOfModelIso_center P P j₁ j₂ (pairLinearCoordinateIso K) I hI
    (l₁ a)).trans ((congrArg (pairLinearCoordinateIso K).hom hx).trans (hpoint.trans hy.symm))

end AnabelianGeometry.WeightFiltration
