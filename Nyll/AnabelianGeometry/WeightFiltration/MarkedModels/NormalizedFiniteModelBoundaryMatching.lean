module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.CanonicalFiniteModelScalarExtension
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelBoundaryCoordinateChange

/-! # The selected place labels after normalization and scalar extension -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.GeometricFundamentalGroup AnabelianGeometry.ProjectiveLine

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

section OneCurve

variable (k E L κ : Type) [Field k] [Field E] [Field L] [Field κ] [Infinite E] [Infinite κ]
    [Algebra k E] [Algebra k L] [Algebra k κ] [Algebra E L] [Algebra E κ] [Algebra L κ]
    [IsScalarTower k E L] [IsScalarTower k E κ] [IsScalarTower k L κ] [IsScalarTower E L κ]
    {C : Scheme} (c : C ⟶ Spec (.of k)) (U : C.Opens)
    (M N : GenusZeroFiniteRationalModel k E c U)
    (F : (E × E) ≃ₗ[E] (E × E))

local notation "f" => U.ι ≫ c
local notation "P" => projectiveLineRatFuncModel κ
local notation "j" => finiteRationalModelBoundaryChart k E κ f M.labels M.openIso M.openBase
local notation "NL" => GenusZeroFiniteRationalModel.scalarExtension k E L c U N
/-- The boundary chart of the selected normalized model after scalar extension. -/
abbrev normalizedScalarExtensionChart : pullback (specMap k κ) f ⟶
    projectiveLineScheme κ :=
  finiteRationalModelBoundaryChart k L κ f (NL).labels (NL).openIso (NL).openBase

local notation "jL" => normalizedScalarExtensionChart k E L κ c U N
local notation "H" => pairLinearCoordinateIso (linearEquivFieldMap (algebraMap E κ) F)

/-- The normalized model over the common radical field uses precisely the
lifted normalization on the same original geometric chart. -/
theorem finiteRationalModelBoundaryChart_normalizedScalarExtension
    (hF : N.properIso = M.properIso ≪≫ pairLinearCoordinateIso F) :
    jL = j ≫ (H).hom := by
  have h := finiteRationalModelBoundaryChart_scalarExtension k E L κ f
    N.labels N.openIso N.openBase
  exact h.trans (finiteRationalModelBoundaryChart_coordinateChange k E κ c U M N F hF)

/-- The relabeling is the actual change of projective coordinates over the
identity of the original geometric open. -/
def finiteRationalModelNormalizedPlaceEquiv
    (hF : N.properIso = M.properIso ≪≫ pairLinearCoordinateIso F) :
    (P).openBoundaryPlaces j ≃ (P).openBoundaryPlaces jL :=
  boundaryPlaceEquivOfModelIso P P j jL H (Iso.refl (pullback (specMap k κ) f))
    ((Category.id_comp jL).trans
      (finiteRationalModelBoundaryChart_normalizedScalarExtension k E L κ c U M N F hF))

/-- The actual change of chart sends every original place to its selected
scalar-extended normalized label. -/
theorem finiteRationalModelNormalizedPlaceEquiv_labels
    (hproper : N.properIso = M.properIso ≪≫ pairLinearCoordinateIso F)
    (r : M.labels ≃ N.labels)
    (hF : ∀ v : M.labels, projectiveLinearEquiv F v.val = (r v).val) (v : M.labels) :
    let p := finiteRationalModelBoundaryLabels k E κ f M.labels M.openIso M.openBase v
    let a := configurationScalarExtensionLabels E L N.labels (r v)
    let q := finiteRationalModelBoundaryLabels k L κ f (NL).labels (NL).openIso (NL).openBase a
    finiteRationalModelNormalizedPlaceEquiv k E L κ c U M N F hproper p = q := by
  intro p a q
  have hp := finiteRationalModelBoundaryLabels_center k E κ f M.labels M.openIso M.openBase v
  have hq := finiteRationalModelBoundaryLabels_center k L κ f
    (NL).labels (NL).openIso (NL).openBase a
  have ha : projectiveFieldMap (algebraMap L κ) a.val =
      projectiveFieldMap (algebraMap E κ) (r v).val := by
    change projectiveFieldMap (algebraMap L κ)
      (configurationScalarExtensionLabels E L N.labels (r v)).val = _
    rw [configurationScalarExtensionLabels_apply_val, ← projectiveFieldMap_comp,
      ← IsScalarTower.algebraMap_eq E L κ]
  have hpoint : (H).hom (projectiveRationalPoint (projectiveFieldMap (algebraMap E κ) v.val)) =
      projectiveRationalPoint (projectiveFieldMap (algebraMap L κ) a.val) := by
    rw [pairLinearCoordinateIso_projectiveRationalPoint, projectiveLinearEquiv_fieldMap, hF v, ha]
  let I := Iso.refl (pullback (specMap k κ) f)
  let hI : I.hom ≫ jL = j ≫ (H).hom := (Category.id_comp jL).trans
    (finiteRationalModelBoundaryChart_normalizedScalarExtension k E L κ c U M N F hproper)
  apply Subtype.ext
  apply (P).placeEquiv.symm.injective
  apply Subtype.ext
  exact (boundaryPlaceEquivOfModelIso_center P P j jL H I hI p).trans
    ((congrArg (H).hom hp).trans (hpoint.trans hq.symm))

end OneCurve

/-- An original geometric boundary place is identified with the same bare
place of the actual finite rational chart. -/
def finiteRationalModelBarePlaceEquiv
    (k L κ : Type) [Field k] [Field L] [Field κ]
    [Algebra k L] [Algebra k κ] [Algebra L κ] [IsScalarTower k L κ]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (s : Finset (Projectivization L (L × L)))
    (J : pullback (specMap k L) f ≅ (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π L 1) = pullback.fst (specMap k L) f) :
    (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (finiteRationalModelBoundaryChart k L κ f s J hJ) ≃
      (projectiveLineRatFuncModel κ).openBoundaryPlaces
        (rationalConfigurationBaseChangeChart L κ s) :=
  Set.equivOfEq (openBoundaryPlaces_comp_iso (projectiveLineRatFuncModel κ)
    ((geometricConstantCoverIso k L κ f).symm ≪≫
      rationalModelGeometricIso k L κ f s J hJ)
    (rationalConfigurationBaseChangeChart L κ s))

theorem finiteRationalModelBarePlaceEquiv_labels
    (k L κ : Type) [Field k] [Field L] [Field κ]
    [Algebra k L] [Algebra k κ] [Algebra L κ] [IsScalarTower k L κ]
    {X : Scheme} (f : X ⟶ Spec (.of k)) (s : Finset (Projectivization L (L × L)))
    (J : pullback (specMap k L) f ≅ (rationalConfigurationOpen s : Scheme))
    (hJ : J.hom ≫ ((rationalConfigurationOpen s).ι ≫ π L 1) = pullback.fst (specMap k L) f)
    (v : s) :
    finiteRationalModelBarePlaceEquiv k L κ f s J hJ
        (finiteRationalModelBoundaryLabels k L κ f s J hJ v) =
      rationalConfigurationBoundaryPlaceEquiv L κ s v :=
  (finiteRationalModelBarePlaceEquiv k L κ f s J hJ).apply_symm_apply _

/-- The selected new matching commutes with relabeling if its label diagram
does. This applies to the two actual normalized place equivalences. -/
theorem finiteModelBoundaryMatching_commutes_of_labels
    {I J I' J' V W V' W' : Type*}
    (a : I ≃ V) (b : J ≃ W) (a' : I' ≃ V') (b' : J' ≃ W')
    (r : I ≃ I') (s : J ≃ J') (σ : I ≃ J) (σ' : I' ≃ J')
    (τ : V ≃ W) (ρ : V ≃ V') (η : W ≃ W')
    (hτ : ∀ v, τ (a v) = b (σ v))
    (hρ : ∀ v, ρ (a v) = a' (r v)) (hη : ∀ w, η (b w) = b' (s w))
    (hσ : ∀ v, σ' (r v) = s (σ v)) (v : V) :
    η (τ v) = b' (σ' (a'.symm (ρ v))) := by
  obtain ⟨i, rfl⟩ := a.surjective v
  rw [hτ i, hη (σ i), hρ i, Equiv.symm_apply_apply, hσ i]

section Pair

variable (k E L κ : Type) [Field k] [Field E] [Field L] [Field κ] [Infinite E] [Infinite κ]
    [Algebra k E] [Algebra k L] [Algebra k κ] [Algebra E L] [Algebra E κ] [Algebra L κ]
    [IsScalarTower k E L] [IsScalarTower k E κ] [IsScalarTower k L κ] [IsScalarTower E L κ]
    {C D : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (U : C.Opens) (V : D.Opens)
    (M M' : GenusZeroFiniteRationalModel k E c U) (N N' : GenusZeroFiniteRationalModel k E d V)

local notation "P" => projectiveLineRatFuncModel κ
local notation "f" => U.ι ≫ c
local notation "g" => V.ι ≫ d
local notation "j₁" => finiteRationalModelBoundaryChart k E κ f M.labels M.openIso M.openBase
local notation "j₂" => finiteRationalModelBoundaryChart k E κ g N.labels N.openIso N.openBase
local notation "l₁" => finiteRationalModelBoundaryLabels k E κ f M.labels M.openIso M.openBase
local notation "l₂" => finiteRationalModelBoundaryLabels k E κ g N.labels N.openIso N.openBase

/-- The old geometric boundary bijection, after the two actual coordinate
changes, is exactly the chosen scalar extension of the normalized matching. -/
theorem normalizedFiniteModelBoundaryMatching_commutes
    (τ : (P).openBoundaryPlaces j₁ ≃ (P).openBoundaryPlaces j₂)
    (σ : M.labels ≃ N.labels) (σ' : M'.labels ≃ N'.labels)
    (r : M.labels ≃ M'.labels) (s : N.labels ≃ N'.labels)
    (hτ : ∀ v, τ (l₁ v) = l₂ (σ v)) (hσ : ∀ v, σ' (r v) = s (σ v))
    (F G : (E × E) ≃ₗ[E] (E × E))
    (hFM : M'.properIso = M.properIso ≪≫ pairLinearCoordinateIso F)
    (hGN : N'.properIso = N.properIso ≪≫ pairLinearCoordinateIso G)
    (hF : ∀ v : M.labels, projectiveLinearEquiv F v.val = (r v).val)
    (hG : ∀ w : N.labels, projectiveLinearEquiv G w.val = (s w).val) :
    let ML := GenusZeroFiniteRationalModel.scalarExtension k E L c U M'
    let NL := GenusZeroFiniteRationalModel.scalarExtension k E L d V N'
    let a := finiteRationalModelBoundaryLabels k L κ f ML.labels ML.openIso ML.openBase
    let b := finiteRationalModelBoundaryLabels k L κ g NL.labels NL.openIso NL.openBase
    let ρ := finiteRationalModelNormalizedPlaceEquiv k E L κ c U M M' F hFM
    let η := finiteRationalModelNormalizedPlaceEquiv k E L κ d V N N' G hGN
    let σL := configurationScalarExtensionMatching E L σ'
    ∀ v : (P).openBoundaryPlaces j₁, η (τ v) = b (σL (a.symm (ρ v))) := by
  intro ML NL a b ρ η σL v
  let rL := r.trans (configurationScalarExtensionLabels E L M'.labels)
  let sL := s.trans (configurationScalarExtensionLabels E L N'.labels)
  have hρ (j : M.labels) : ρ (l₁ j) = a (rL j) :=
    finiteRationalModelNormalizedPlaceEquiv_labels k E L κ c U M M' F hFM r hF j
  have hη (j : N.labels) : η (l₂ j) = b (sL j) :=
    finiteRationalModelNormalizedPlaceEquiv_labels k E L κ d V N N' G hGN s hG j
  have hσL (j : M.labels) : σL (rL j) = sL (σ j) :=
    (configurationScalarExtensionMatching_apply E L σ' (r j)).trans
      (congrArg (configurationScalarExtensionLabels E L N'.labels) (hσ j))
  exact finiteModelBoundaryMatching_commutes_of_labels l₁ l₂ a b rL sL σ σL τ ρ η
    hτ hρ hη hσL v

/-- The selected normalized matching on the bare finite fields is the
original matching transported through both actual coordinate changes. -/
theorem normalizedFiniteModelBareMatching_commutes
    (τ : (P).openBoundaryPlaces j₁ ≃ (P).openBoundaryPlaces j₂)
    (σ : M.labels ≃ N.labels) (σ' : M'.labels ≃ N'.labels)
    (r : M.labels ≃ M'.labels) (s : N.labels ≃ N'.labels)
    (hτ : ∀ v, τ (l₁ v) = l₂ (σ v)) (hσ : ∀ v, σ' (r v) = s (σ v))
    (F G : (E × E) ≃ₗ[E] (E × E))
    (hFM : M'.properIso = M.properIso ≪≫ pairLinearCoordinateIso F)
    (hGN : N'.properIso = N.properIso ≪≫ pairLinearCoordinateIso G)
    (hF : ∀ v : M.labels, projectiveLinearEquiv F v.val = (r v).val)
    (hG : ∀ w : N.labels, projectiveLinearEquiv G w.val = (s w).val) :
    let ML := GenusZeroFiniteRationalModel.scalarExtension k E L c U M'
    let NL := GenusZeroFiniteRationalModel.scalarExtension k E L d V N'
    let ρ := finiteRationalModelNormalizedPlaceEquiv k E L κ c U M M' F hFM
    let η := finiteRationalModelNormalizedPlaceEquiv k E L κ d V N N' G hGN
    let p := finiteRationalModelBarePlaceEquiv k L κ f ML.labels ML.openIso ML.openBase
    let q := finiteRationalModelBarePlaceEquiv k L κ g NL.labels NL.openIso NL.openBase
    let a := rationalConfigurationBoundaryPlaceEquiv L κ ML.labels
    let b := rationalConfigurationBoundaryPlaceEquiv L κ NL.labels
    let σL := configurationScalarExtensionMatching E L σ'
    ∀ v : (P).openBoundaryPlaces j₁, q (η (τ v)) = b (σL (a.symm (p (ρ v)))) := by
  intro ML NL ρ η p q a b σL v
  let A := finiteRationalModelBoundaryLabels k L κ f ML.labels ML.openIso ML.openBase
  let B := finiteRationalModelBoundaryLabels k L κ g NL.labels NL.openIso NL.openBase
  let z := A.symm (ρ v)
  have hv := normalizedFiniteModelBoundaryMatching_commutes k E L κ c d U V M M' N N'
    τ σ σ' r s hτ hσ F G hFM hGN hF hG v
  have hq : q (η (τ v)) = b (σL z) := (congrArg q hv).trans
    (finiteRationalModelBarePlaceEquiv_labels k L κ g NL.labels NL.openIso NL.openBase (σL z))
  have ha : p (ρ v) = a z :=
    (congrArg p (A.apply_symm_apply (ρ v))).symm.trans
      (finiteRationalModelBarePlaceEquiv_labels k L κ f ML.labels ML.openIso ML.openBase z)
  exact hq.trans (congrArg (fun w => b (σL w))
    ((a.symm_apply_apply z).symm.trans (congrArg a.symm ha.symm)))

end Pair

end AnabelianGeometry.WeightFiltration
