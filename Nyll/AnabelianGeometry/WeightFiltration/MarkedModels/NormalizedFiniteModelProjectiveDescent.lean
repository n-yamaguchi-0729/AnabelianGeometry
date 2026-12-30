module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.DescendedSchemeIsoGeometricComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteRationalModelProjectiveDescent
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.NormalizedFiniteModelRecoveryChart
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.RecoveredFiniteModelBoundaryAction

/-!
# Descending the normalized recovery at the enlarged finite field

The recovered finite open map is compared with the original geometric charts.
Its matching on the original boundary is the same Galois-equivariant matching
used before normalization and enlargement.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.ProjectiveLine
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

section Descent

variable (k E L κ : Type) [Field k] [Field E] [Field L] [Field κ]
    [Infinite E] [Infinite L] [CharZero κ] [IsAlgClosed κ]
    [Algebra k E] [Algebra k L] [Algebra k κ] [Algebra E L] [Algebra E κ] [Algebra L κ]
    [IsScalarTower k E L] [IsScalarTower k E κ] [IsScalarTower k L κ] [IsScalarTower E L κ]
    [FiniteDimensional k L] [_root_.IsGalois k L] [Normal k κ]
    {C D : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (U : C.Opens) (V : D.Opens) [GeometricallyConnected (U.ι ≫ c)]
    (M M' : GenusZeroFiniteRationalModel k E c U)
    (N N' : GenusZeroFiniteRationalModel k E d V)

local notation "f" => U.ι ≫ c
local notation "g" => V.ι ≫ d
local notation "P" => projectiveLineRatFuncModel κ
local notation "j₁" => finiteRationalModelBoundaryChart k E κ f M.labels M.openIso M.openBase
local notation "j₂" => finiteRationalModelBoundaryChart k E κ g N.labels N.openIso N.openBase
local notation "l₁" => finiteRationalModelBoundaryLabels k E κ f M.labels M.openIso M.openBase
local notation "l₂" => finiteRationalModelBoundaryLabels k E κ g N.labels N.openIso N.openBase
local notation "ML" => GenusZeroFiniteRationalModel.scalarExtension k E L c U M'
local notation "NL" => GenusZeroFiniteRationalModel.scalarExtension k E L d V N'

/-- Descend the actual recovered map over the enlarged normalized models,
preserving the finite square and using the original geometric coefficient action. -/
theorem exists_descended_normalizedFiniteModelProjectiveReconstruction
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ (U : Scheme))
    (eC₁ : (P).C ≅ pullback c (specMap k κ)) (eC₂ : (P).C ≅ pullback d (specMap k κ))
    (heC₁ : eC₁.hom ≫ pullback.snd c (specMap k κ) = (P).toBase)
    (heC₂ : eC₂.hom ≫ pullback.snd d (specMap k κ) = (P).toBase)
    (hproj₁ : j₁ ≫ eC₁.hom ≫ pullback.fst c (specMap k κ) =
      pullback.snd (specMap k κ) f ≫ U.ι)
    (hproj₂ : j₂ ≫ eC₂.hom ≫ pullback.fst d (specMap k κ) =
      pullback.snd (specMap k κ) g ≫ V.ι)
    (hbase₁ : j₁ ≫ (P).toBase = pullback.fst (specMap k κ) f)
    (hbase₂ : j₂ ≫ (P).toBase = pullback.fst (specMap k κ) g)
    (τ : (P).openBoundaryPlaces j₁ ≃ (P).openBoundaryPlaces j₂)
    (σ : M.labels ≃ N.labels) (hlabels : ∀ v, τ (l₁ v) = l₂ (σ v))
    (hGalois : finiteRationalModelBoundaryGaloisEquivariant k E κ c d U V M N eC₁ eC₂ τ)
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
    ∃ (J : (U : Scheme) ≅ (V : Scheme)) (hJ : J.hom ≫ g = f),
      (pullback.snd (specMap k L) f ≫ J.hom = IL.hom ≫ pullback.snd (specMap k L) g) ∧
      ∃ K : (κ × κ) ≃ₗ[κ] (κ × κ),
        (pairLinearCoordinateIso K).hom ≫ (P).toBase = (P).toBase ∧
        ∃ hChart : (coefficientBaseChangeSchemeIso (specMap k κ) f g J hJ).hom ≫ j₂ =
            j₁ ≫ (pairLinearCoordinateIso K).hom,
          boundaryPlaceEquivOfModelIso P P j₁ j₂ (pairLinearCoordinateIso K)
              (coefficientBaseChangeSchemeIso (specMap k κ) f g J hJ) hChart = τ ∧
          ∀ v : M.labels, projectiveLinearEquiv K (projectiveFieldMap (algebraMap E κ) v.val) =
            projectiveFieldMap (algebraMap E κ) (σ v).val := by
  intro IL
  let A := ML
  let B := NL
  let gA := (rationalConfigurationOpen A.labels).ι ≫ π L 1
  let gB := (rationalConfigurationOpen B.labels).ι ≫ π L 1
  let hIL : IL.hom ≫ pullback.fst (specMap k L) g = pullback.fst (specMap k L) f :=
    finiteRationalModelReconstructionIso_hom_base k L f g gA gB A.openIso B.openIso
      A.openBase B.openBase I hI
  obtain ⟨K, hRecovered, hMatchRecovered⟩ :=
    normalizedFiniteModelProjectiveReconstruction_geometric_chart k E L κ c d U V M M' N N'
      σ σ' r s hσ F G hFproper hGproper hF hG H hH I hI hIchart
  obtain ⟨J, hJ, hComp⟩ :=
    exists_descended_finiteRationalModelProjectiveReconstruction_of_geometric_chart
      k E κ c d U V M N L xi eC₁ eC₂ heC₁ heC₂ hproj₁ hproj₂ hbase₁ hbase₂
      τ σ hlabels IL hIL K hRecovered hMatchRecovered hGalois
  let Jκ := coefficientBaseChangeSchemeIso (specMap k κ) f g J hJ
  have hChart : Jκ.hom ≫ j₂ = j₁ ≫ (pairLinearCoordinateIso K).hom :=
    coefficientBaseChangeSchemeIso_chart_of_finite_reconstruction
      k L κ f g IL hIL J hJ hComp j₁ j₂ (pairLinearCoordinateIso K).hom hRecovered
  refine ⟨J, hJ, hComp, K, linearCoordinateIso_hom_comp_π (finCoordinateEquiv K), hChart, ?_,
    hMatchRecovered⟩
  exact finiteRationalModelBoundaryMatching_eq_of_projective_reconstruction
    k E κ f g M.labels N.labels M.openIso N.openIso M.openBase N.openBase
    Jκ K hChart τ σ hlabels hMatchRecovered

end Descent

end AnabelianGeometry.WeightFiltration
