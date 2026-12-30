module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.CanonicalFiniteModelScalarExtension
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelBoundaryCoordinateChange
public import Nyll.AnabelianGeometry.WeightFiltration.ProjectiveNormalizationReconstruction
public import Nyll.AnabelianGeometry.WeightFiltration.RationalModels.FiniteRationalReconstructionGeometry

/-! # The normalized finite recovery in the original geometric charts -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem projectiveLinearEquiv_scalarExtendedLabel
    (E L κ : Type) [Field E] [Field L] [Field κ]
    [Algebra E L] [Algebra L κ] [Algebra E κ] [IsScalarTower E L κ]
    (F : (E × E) ≃ₗ[E] (E × E))
    (s : Finset (Projectivization E (E × E))) (x : Projectivization E (E × E)) (v : s)
    (hv : projectiveLinearEquiv F x = v.val) :
    projectiveLinearEquiv (linearEquivFieldMap (algebraMap E κ) F)
        (projectiveFieldMap (algebraMap E κ) x) =
      projectiveFieldMap (algebraMap L κ) (configurationScalarExtensionLabels E L s v).val := by
  rw [projectiveLinearEquiv_fieldMap, hv, configurationScalarExtensionLabels_apply_val,
    ← projectiveFieldMap_comp, ← IsScalarTower.algebraMap_eq E L κ]

section Matching

variable (k E L κ : Type) [Field k] [Field E] [Field L] [Field κ]
    [Infinite E] [Infinite L] [IsAlgClosed κ]
    [Algebra k E] [Algebra k L] [Algebra k κ] [Algebra E L] [Algebra E κ] [Algebra L κ]
    [IsScalarTower k E L] [IsScalarTower k E κ] [IsScalarTower k L κ] [IsScalarTower E L κ]
    {C D : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (U : C.Opens) (V : D.Opens)
    (M M' : GenusZeroFiniteRationalModel k E c U)
    (N N' : GenusZeroFiniteRationalModel k E d V)

local notation "f" => U.ι ≫ c
local notation "g" => V.ι ≫ d
local notation "j₁" => finiteRationalModelBoundaryChart k E κ f M.labels M.openIso M.openBase
local notation "j₂" => finiteRationalModelBoundaryChart k E κ g N.labels N.openIso N.openBase
local notation "ML" => GenusZeroFiniteRationalModel.scalarExtension k E L c U M'
local notation "NL" => GenusZeroFiniteRationalModel.scalarExtension k E L d V N'

/-- The same finite isomorphism recovers the original chart map and the
prescribed original coordinates, after removing normalization and enlargement. -/
theorem normalizedFiniteModelProjectiveReconstruction_geometric_chart
    (σ : M.labels ≃ N.labels)
    (σ' : M'.labels ≃ N'.labels) (r : M.labels ≃ M'.labels) (s : N.labels ≃ N'.labels)
    (hσ : ∀ v, σ' (r v) = s (σ v))
    (F G : (E × E) ≃ₗ[E] (E × E))
    (hFproper : M'.properIso = M.properIso ≪≫ pairLinearCoordinateIso F)
    (hGproper : N'.properIso = N.properIso ≪≫ pairLinearCoordinateIso G)
    (hF : ∀ v : M.labels, projectiveLinearEquiv F v.val = (r v).val)
    (hG : ∀ v : N.labels, projectiveLinearEquiv G v.val = (s v).val)
    (H : (L × L) ≃ₗ[L] (L × L))
    (hH : ∀ v : (ML).labels, projectiveLinearEquiv H v.val =
      (configurationScalarExtensionMatching E L σ' v).val)
    (I : (rationalConfigurationOpen (ML).labels : Scheme) ≅
      (rationalConfigurationOpen (NL).labels : Scheme))
    (hI : I.hom ≫ ((rationalConfigurationOpen (NL).labels).ι ≫ π L 1) =
      (rationalConfigurationOpen (ML).labels).ι ≫ π L 1)
    (hIchart : I.hom ≫ (rationalConfigurationOpen (NL).labels).ι =
      (rationalConfigurationOpen (ML).labels).ι ≫ (pairLinearCoordinateIso H).hom) :
    let IL := finiteRationalModelReconstructionIso k L f g (ML).openIso (NL).openIso I
    let hIL := finiteRationalModelReconstructionIso_hom_base k L f g
      ((rationalConfigurationOpen (ML).labels).ι ≫ π L 1)
      ((rationalConfigurationOpen (NL).labels).ι ≫ π L 1)
      (ML).openIso (NL).openIso (ML).openBase (NL).openBase I hI
    ∃ K : (κ × κ) ≃ₗ[κ] (κ × κ),
      (constantCoverIsoScalarExtension k L κ f g IL hIL).hom ≫ j₂ =
        j₁ ≫ (pairLinearCoordinateIso K).hom ∧
      ∀ v : M.labels, projectiveLinearEquiv K (projectiveFieldMap (algebraMap E κ) v.val) =
        projectiveFieldMap (algebraMap E κ) (σ v).val := by
  intro IL hIL
  let A := ML
  let B := NL
  let Iκ := constantCoverIsoScalarExtension k L κ f g IL hIL
  let Fκ := linearEquivFieldMap (algebraMap E κ) F
  let Gκ := linearEquivFieldMap (algebraMap E κ) G
  let Hκ := linearEquivFieldMap (algebraMap L κ) H
  let jM' := finiteRationalModelBoundaryChart k E κ f M'.labels M'.openIso M'.openBase
  let jN' := finiteRationalModelBoundaryChart k E κ g N'.labels N'.openIso N'.openBase
  let jA := finiteRationalModelBoundaryChart k L κ f A.labels A.openIso A.openBase
  let jB := finiteRationalModelBoundaryChart k L κ g B.labels B.openIso B.openBase
  have hjA : jA = jM' :=
    finiteRationalModelBoundaryChart_scalarExtension k E L κ f M'.labels M'.openIso M'.openBase
  have hjB : jB = jN' :=
    finiteRationalModelBoundaryChart_scalarExtension k E L κ g N'.labels N'.openIso N'.openBase
  have hjM : jM' = j₁ ≫ (pairLinearCoordinateIso Fκ).hom :=
    finiteRationalModelBoundaryChart_coordinateChange k E κ c U M M' F hFproper
  have hjN : jN' = j₂ ≫ (pairLinearCoordinateIso Gκ).hom :=
    finiteRationalModelBoundaryChart_coordinateChange k E κ d V N N' G hGproper
  have hChart : Iκ.hom ≫ jB = jA ≫ (pairLinearCoordinateIso Hκ).hom :=
    finiteRationalModelReconstructionIso_geometric_chart k L κ f g A.labels B.labels
      A.openIso B.openIso A.openBase B.openBase I hI H hIchart
  have hNormalized : Iκ.hom ≫ jN' = jM' ≫ (pairLinearCoordinateIso Hκ).hom :=
    (congrArg (Iκ.hom ≫ ·) hjB.symm).trans
      (hChart.trans (congrArg (· ≫ (pairLinearCoordinateIso Hκ).hom) hjA))
  let x (v : M.labels) := projectiveFieldMap (algebraMap E κ) v.val
  let y (v : M.labels) := projectiveFieldMap (algebraMap E κ) (σ v).val
  have hMatch (v : M.labels) : projectiveLinearEquiv Hκ (projectiveLinearEquiv Fκ (x v)) =
      projectiveLinearEquiv Gκ (y v) := by
    let q := configurationScalarExtensionLabels E L M'.labels (r v)
    let q' := configurationScalarExtensionLabels E L N'.labels (s (σ v))
    have hq : configurationScalarExtensionMatching E L σ' q = q' :=
      (configurationScalarExtensionMatching_apply E L σ' (r v)).trans
        (congrArg (configurationScalarExtensionLabels E L N'.labels) (hσ v))
    have hx : projectiveLinearEquiv Fκ (x v) = projectiveFieldMap (algebraMap L κ) q.val :=
      projectiveLinearEquiv_scalarExtendedLabel E L κ F M'.labels v.val (r v) (hF v)
    have hy : projectiveLinearEquiv Gκ (y v) = projectiveFieldMap (algebraMap L κ) q'.val :=
      projectiveLinearEquiv_scalarExtendedLabel E L κ G N'.labels (σ v).val (s (σ v)) (hG (σ v))
    have hHq : projectiveLinearEquiv H q.val = q'.val :=
      (hH q).trans (congrArg Subtype.val hq)
    exact (congrArg (projectiveLinearEquiv Hκ) hx).trans
      ((projectiveLinearEquiv_fieldMap (algebraMap L κ) H q.val).trans
        ((congrArg (projectiveFieldMap (algebraMap L κ)) hHq).trans hy.symm))
  obtain ⟨hRecovered, hMatchRecovered⟩ := projectiveNormalization_undo_reconstruction κ
    Iκ j₁ jM' j₂ jN' Fκ Gκ Hκ hjM hjN hNormalized x y hMatch
  exact ⟨(Fκ.trans Hκ).trans Gκ.symm, hRecovered, hMatchRecovered⟩

end Matching

end AnabelianGeometry.WeightFiltration
