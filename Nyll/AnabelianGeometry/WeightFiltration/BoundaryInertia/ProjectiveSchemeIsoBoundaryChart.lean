module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ProjectiveLine.LinearSchemeScalarExtension
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.BoundaryModelTransport
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison

/-! # The boundary labels of the recovered projective map -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProjSpace
open AlgebraicCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Base change of the recovered open isomorphism gives the same
coordinate map on the original projective chart. -/
theorem rationalConfiguration_modelIso_chart_square
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [Infinite k] [Infinite κ]
    (s t : Finset (Projectivization k (k × k)))
    (H : (k × k) ≃ₗ[k] (k × k))
    (I : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme))
    (hI : I.hom ≫ ((rationalConfigurationOpen t).ι ≫ π k 1) =
      (rationalConfigurationOpen s).ι ≫ π k 1)
    (hChart : I.hom ≫ (rationalConfigurationOpen t).ι =
      (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso H).hom) :
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    let g := (rationalConfigurationOpen t).ι ≫ π k 1
    let J := coefficientBaseChangeSchemeIso (Spec.algebraMap k κ) f g I hI
    let C := pairLinearCoordinateIso (linearEquivFieldMap (algebraMap k κ) H)
    J.hom ≫ rationalConfigurationBaseChangeChart k κ t =
      rationalConfigurationBaseChangeChart k κ s ≫ C.hom := by
  intro f g J C
  have hC : C.hom ≫ π κ 1 = π κ 1 :=
    linearCoordinateIso_hom_comp_π (finCoordinateEquiv (linearEquivFieldMap (algebraMap k κ) H))
  have hCMap : C.hom ≫ map k κ 1 = map k κ 1 ≫ (pairLinearCoordinateIso H).hom :=
    pairLinearCoordinateIso_fieldMap k κ H
  have hJsnd : J.hom ≫ pullback.snd (Spec.algebraMap k κ) g =
      pullback.snd (Spec.algebraMap k κ) f ≫ I.hom :=
    coefficientBaseChangeSchemeIso_snd (Spec.algebraMap k κ) f g I hI
  have hJfst : J.hom ≫ pullback.fst (Spec.algebraMap k κ) g =
      pullback.fst (Spec.algebraMap k κ) f :=
    coefficientBaseChangeSchemeIso_fst (Spec.algebraMap k κ) f g I hI
  apply (isPullback_map k κ 1).hom_ext
  · calc
      (J.hom ≫ rationalConfigurationBaseChangeChart k κ t) ≫ map k κ 1 =
          J.hom ≫ pullback.snd (Spec.algebraMap k κ) g ≫ (rationalConfigurationOpen t).ι := by
        rw [Category.assoc, rationalConfigurationBaseChangeChart_comp_map]
      _ = pullback.snd (Spec.algebraMap k κ) f ≫ I.hom ≫ (rationalConfigurationOpen t).ι := by
        calc
          _ = (J.hom ≫ pullback.snd (Spec.algebraMap k κ) g) ≫
              (rationalConfigurationOpen t).ι := (Category.assoc _ _ _).symm
          _ = (pullback.snd (Spec.algebraMap k κ) f ≫ I.hom) ≫
              (rationalConfigurationOpen t).ι :=
            congrArg (· ≫ (rationalConfigurationOpen t).ι) hJsnd
          _ = _ := Category.assoc _ _ _
      _ = pullback.snd (Spec.algebraMap k κ) f ≫
          (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso H).hom := by
        rw [hChart]
      _ = (rationalConfigurationBaseChangeChart k κ s ≫ C.hom) ≫ map k κ 1 := by
        rw [Category.assoc, hCMap]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (pairLinearCoordinateIso H).hom)
            (rationalConfigurationBaseChangeChart_comp_map k κ s).symm).trans
            (Category.assoc _ _ _))
  · rw [Category.assoc, Category.assoc, hC, rationalConfigurationBaseChangeChart_comp_π,
      rationalConfigurationBaseChangeChart_comp_π, hJfst]

/-- The actual place bijection of the recovered projective map is the
given permutation of the rational cusp labels. -/
theorem rationalConfiguration_modelIso_boundaryPlaceEquiv
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [Infinite k] [Infinite κ]
    (s t : Finset (Projectivization k (k × k)))
    (H : (k × k) ≃ₗ[k] (k × k)) (τ : s ≃ t)
    (hτ : ∀ c : s, projectiveLinearEquiv H c.val = (τ c).val)
    (I : (rationalConfigurationOpen s : Scheme) ≅ (rationalConfigurationOpen t : Scheme))
    (hI : I.hom ≫ ((rationalConfigurationOpen t).ι ≫ π k 1) =
      (rationalConfigurationOpen s).ι ≫ π k 1)
    (hChart : I.hom ≫ (rationalConfigurationOpen t).ι =
      (rationalConfigurationOpen s).ι ≫ (pairLinearCoordinateIso H).hom) :
    let f := (rationalConfigurationOpen s).ι ≫ π k 1
    let g := (rationalConfigurationOpen t).ι ≫ π k 1
    let J := coefficientBaseChangeSchemeIso (Spec.algebraMap k κ) f g I hI
    let C := pairLinearCoordinateIso (linearEquivFieldMap (algebraMap k κ) H)
    let hJ := rationalConfiguration_modelIso_chart_square k κ s t H I hI hChart
    let M := projectiveLineRatFuncModel κ
    let jU := rationalConfigurationBaseChangeChart k κ s
    let jV := rationalConfigurationBaseChangeChart k κ t
    ∀ c : s, boundaryPlaceEquivOfModelIso M M jU jV C J hJ
        (rationalConfigurationBoundaryPlaceEquiv k κ s c) =
      rationalConfigurationBoundaryPlaceEquiv k κ t (τ c) := by
  intro f g J C hJ M jU jV c
  have hPoint : C.hom (rationalConfigurationGeometricPoint k κ c.val) =
      rationalConfigurationGeometricPoint k κ (τ c).val := by
    apply (map_eq_projectiveRationalPoint_iff k κ (τ c).val _).mp
    have hSquare :
        map k κ 1 (C.hom (rationalConfigurationGeometricPoint k κ c.val)) =
          (pairLinearCoordinateIso H).hom
            (map k κ 1 (rationalConfigurationGeometricPoint k κ c.val)) :=
      congrArg (fun m : projectiveLineScheme κ ⟶ projectiveLineScheme k =>
        m (rationalConfigurationGeometricPoint k κ c.val))
        (pairLinearCoordinateIso_fieldMap k κ H)
    exact hSquare.trans ((congrArg (pairLinearCoordinateIso H).hom
      (map_rationalConfigurationGeometricPoint k κ c.val)).trans
        ((pairLinearCoordinateIso_projectiveRationalPoint H c.val).trans
          (congrArg projectiveRationalPoint (hτ c))))
  apply Subtype.ext
  apply M.placeEquiv.symm.injective
  apply Subtype.ext
  change (M.placeEquiv.symm
      (boundaryPlaceEquivOfModelIso M M jU jV C J hJ
        (rationalConfigurationBoundaryPlace k κ s c)).val).val =
    (M.placeEquiv.symm (rationalConfigurationBoundaryPlace k κ t (τ c)).val).val
  exact (boundaryPlaceEquivOfModelIso_center M M jU jV C J hJ
    (rationalConfigurationBoundaryPlace k κ s c)).trans
      ((congrArg C.hom (rationalConfigurationBoundaryPlace_center k κ s c)).trans
        (hPoint.trans (rationalConfigurationBoundaryPlace_center k κ t (τ c)).symm))

end AnabelianGeometry.WeightFiltration
