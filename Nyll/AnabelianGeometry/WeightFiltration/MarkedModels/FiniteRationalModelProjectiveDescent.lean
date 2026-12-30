module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.FiniteModelBoundaryLabels
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalGenusZeroFiniteModelSupply
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.ProjectiveBoundaryDescent
public import Nyll.AnabelianGeometry.WeightFiltration.RationalModels.FiniteRationalReconstructionGeometry

/-!
# Descent of the projective map recovered over the finite constants

The recovered finite map in the actual original open charts descends provided
its label action is the original geometric Galois-equivariant correspondence.
The descended map retains the actual finite base-change square.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.ProjSpace AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.ArithmeticIsomorphisms AnabelianGeometry.ProjectiveLine NeronModelInfra
open scoped RatFunc

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k E κ : Type) [Field k] [Field E] [Field κ]
    [Algebra k E] [Algebra k κ] [Algebra E κ] [IsScalarTower k E κ]
    {C D : Scheme} (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
    (U : C.Opens) (V : D.Opens)
    (M : GenusZeroFiniteRationalModel k E c U) (N : GenusZeroFiniteRationalModel k E d V)

local notation "f" => U.ι ≫ c
local notation "g" => V.ι ≫ d
local notation "P" => projectiveLineRatFuncModel κ
local notation "j₁" => finiteRationalModelBoundaryChart k E κ f M.labels M.openIso M.openBase
local notation "j₂" => finiteRationalModelBoundaryChart k E κ g N.labels N.openIso N.openBase
local notation "l₁" => finiteRationalModelBoundaryLabels k E κ f M.labels M.openIso M.openBase
local notation "l₂" => finiteRationalModelBoundaryLabels k E κ g N.labels N.openIso N.openBase

/-- Pull the original geometric boundary correspondence back to the actual
finite labels of both models. -/
def finiteRationalModelBoundaryMatching
    (τ : (P).openBoundaryPlaces j₁ ≃ (P).openBoundaryPlaces j₂) : M.labels ≃ N.labels :=
  (l₁).trans (τ.trans (l₂).symm)

@[simp]
theorem finiteRationalModelBoundaryMatching_apply
    (τ : (P).openBoundaryPlaces j₁ ≃ (P).openBoundaryPlaces j₂) (v : M.labels) :
    l₂ (finiteRationalModelBoundaryMatching k E κ c d U V M N τ v) = τ (l₁ v) := by
  simp only [finiteRationalModelBoundaryMatching, Equiv.trans_apply, Equiv.apply_symm_apply]

variable [IsAlgClosed κ]

/-- The original coefficient action on the recovered geometric place correspondence. -/
abbrev finiteRationalModelBoundaryGaloisEquivariant
    (eC₁ : (P).C ≅ pullback c (specMap k κ)) (eC₂ : (P).C ≅ pullback d (specMap k κ))
    (τ : (P).openBoundaryPlaces j₁ ≃ (P).openBoundaryPlaces j₂) : Prop :=
    ∀ γ : Gal(κ/k),
      ∃ (θ₁ θ₂ : (P).C ≅ (P).C) (g₁ g₂ : SemilinearAut κ (RatFunc κ)),
        (θ₁.hom ≫ eC₁.hom ≫ pullback.fst c (specMap k κ) =
            eC₁.hom ≫ pullback.fst c (specMap k κ) ∧
          θ₁.hom ≫ (P).toBase = (P).toBase ≫ Spec.map (CommRingCat.ofHom γ.toRingHom) ∧
          SemilinearAut.baseAut g₁ = γ.toRingEquiv ∧
          ∀ v w : SchemeHomOver (𝟙 (Spec (.of κ))) (P).toBase,
            w.val ≫ θ₁.hom = Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ v.val →
              (P).pointEquivPlace w = g₁ • (P).pointEquivPlace v) ∧
        (θ₂.hom ≫ eC₂.hom ≫ pullback.fst d (specMap k κ) =
            eC₂.hom ≫ pullback.fst d (specMap k κ) ∧
          θ₂.hom ≫ (P).toBase = (P).toBase ≫ Spec.map (CommRingCat.ofHom γ.toRingHom) ∧
          SemilinearAut.baseAut g₂ = γ.toRingEquiv ∧
          ∀ v w : SchemeHomOver (𝟙 (Spec (.of κ))) (P).toBase,
            w.val ≫ θ₂.hom = Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ v.val →
              (P).pointEquivPlace w = g₂ • (P).pointEquivPlace v) ∧
        ∃ (hS₁ : ∀ v : Place κ (RatFunc κ), v ∈ (P).openBoundaryPlaces j₁ ↔
              g₁ • v ∈ (P).openBoundaryPlaces j₁)
          (hS₂ : ∀ v : Place κ (RatFunc κ), v ∈ (P).openBoundaryPlaces j₂ ↔
              g₂ • v ∈ (P).openBoundaryPlaces j₂),
          ∀ v : (P).openBoundaryPlaces j₁,
            τ ⟨g₁ • v.val, (hS₁ v.val).mp v.property⟩ =
              ⟨g₂ • (τ v).val, (hS₂ (τ v).val).mp (τ v).property⟩

variable [CharZero κ] [Normal k κ] [GeometricallyConnected (U.ι ≫ c)]

/-- Descent in the original charts, with the finite map allowed to be recovered
at a different finite Galois field in the same coefficient closure. -/
theorem exists_descended_finiteRationalModelProjectiveReconstruction_of_geometric_chart
    (L : Type) [Field L] [Algebra k L] [Algebra L κ] [IsScalarTower k L κ]
    [FiniteDimensional k L] [_root_.IsGalois k L]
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
    (IL : pullback (specMap k L) f ≅ pullback (specMap k L) g)
    (hIL : IL.hom ≫ pullback.fst (specMap k L) g = pullback.fst (specMap k L) f)
    (Fκ : (κ × κ) ≃ₗ[κ] (κ × κ))
    (hFκ : (constantCoverIsoScalarExtension k L κ f g IL hIL).hom ≫ j₂ =
      j₁ ≫ (pairLinearCoordinateIso Fκ).hom)
    (hxy : ∀ v : M.labels,
      projectiveLinearEquiv Fκ (projectiveFieldMap (algebraMap E κ) v.val) =
        projectiveFieldMap (algebraMap E κ) (σ v).val)
    (hGalois : finiteRationalModelBoundaryGaloisEquivariant k E κ c d U V M N eC₁ eC₂ τ) :
    ∃ J : (U : Scheme) ≅ (V : Scheme), J.hom ≫ g = f ∧
      pullback.snd (specMap k L) f ≫ J.hom = IL.hom ≫ pullback.snd (specMap k L) g := by
  let _ := finiteRationalModelBoundaryChart_isOpenImmersion k E κ f M.labels M.openIso M.openBase
  let _ := finiteRationalModelBoundaryChart_isOpenImmersion k E κ g N.labels N.openIso N.openBase
  let x (v : M.labels) := projectiveFieldMap (algebraMap E κ) v.val
  let y (v : M.labels) := projectiveFieldMap (algebraMap E κ) (σ v).val
  have hx : Function.Injective x := fun _ _ h =>
    Subtype.ext (projectiveFieldMap_injective (algebraMap E κ) h)
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card M.labels := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using M.card_ge_three
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hab : t 0 ≠ t 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (t.injective h)
  have hda : t 2 ≠ t 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (t.injective h)
  have hdb : t 2 ≠ t 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (t.injective h)
  apply exists_schemeIso_of_equivariant_projective_cusps k L κ c U.ι d V.ι xi
    eC₁ eC₂ heC₁ heC₂ j₁ j₂ hproj₁ hproj₂ hbase₁ hbase₂ IL hIL Fκ hFκ
    τ x y hx (t 0) (t 1) (t 2) hab hda hdb l₁
  · exact finiteRationalModelBoundaryLabels_apply_val k E κ f M.labels M.openIso M.openBase
  · intro v
    exact (congrArg Subtype.val (hlabels v)).trans
      (finiteRationalModelBoundaryLabels_apply_val k E κ g N.labels N.openIso N.openBase (σ v))
  · exact hxy
  · intro γ
    obtain ⟨θ₁, θ₂, g₁, g₂, h₁, h₂, hS₁, _hS₂, hτ⟩ := hGalois γ
    exact ⟨θ₁, θ₂, g₁, g₂, h₁, h₂, hS₁, fun v => congrArg Subtype.val (hτ v)⟩

variable [Infinite E] [FiniteDimensional k E] [_root_.IsGalois k E]

/-- The finite recovered map descends with its specified comparison square
as soon as it realizes the original Galois-equivariant place correspondence. -/
theorem exists_descended_finiteRationalModelProjectiveReconstruction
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
    (F : (E × E) ≃ₗ[E] (E × E))
    (hF : ∀ v : M.labels, projectiveLinearEquiv F v.val = (σ v).val)
    (I : (rationalConfigurationOpen M.labels : Scheme) ≅
      (rationalConfigurationOpen N.labels : Scheme))
    (hI : I.hom ≫ ((rationalConfigurationOpen N.labels).ι ≫ π E 1) =
      (rationalConfigurationOpen M.labels).ι ≫ π E 1)
    (hIchart : I.hom ≫ (rationalConfigurationOpen N.labels).ι =
      (rationalConfigurationOpen M.labels).ι ≫ (pairLinearCoordinateIso F).hom)
    (hGalois : finiteRationalModelBoundaryGaloisEquivariant k E κ c d U V M N eC₁ eC₂ τ) :
    let IE := finiteRationalModelReconstructionIso k E f g M.openIso N.openIso I
    ∃ J : (U : Scheme) ≅ (V : Scheme), J.hom ≫ g = f ∧
      pullback.snd (specMap k E) f ≫ J.hom = IE.hom ≫ pullback.snd (specMap k E) g := by
  intro IE
  let gM := (rationalConfigurationOpen M.labels).ι ≫ π E 1
  let gN := (rationalConfigurationOpen N.labels).ι ≫ π E 1
  let hIE : IE.hom ≫ pullback.fst (specMap k E) g = pullback.fst (specMap k E) f :=
    finiteRationalModelReconstructionIso_hom_base k E f g gM gN M.openIso N.openIso
      M.openBase N.openBase I hI
  let Fκ := linearEquivFieldMap (algebraMap E κ) F
  have hFκ : (constantCoverIsoScalarExtension k E κ f g IE hIE).hom ≫ j₂ =
      j₁ ≫ (pairLinearCoordinateIso Fκ).hom :=
    finiteRationalModelReconstructionIso_geometric_chart k E κ f g M.labels N.labels
      M.openIso N.openIso M.openBase N.openBase I hI F hIchart
  have hxy (v : M.labels) :
      projectiveLinearEquiv Fκ (projectiveFieldMap (algebraMap E κ) v.val) =
        projectiveFieldMap (algebraMap E κ) (σ v).val := by
    change projectiveLinearEquiv (linearEquivFieldMap (algebraMap E κ) F) _ = _
    rw [projectiveLinearEquiv_fieldMap, hF v]
  exact exists_descended_finiteRationalModelProjectiveReconstruction_of_geometric_chart
    k E κ c d U V M N E xi eC₁ eC₂ heC₁ heC₂ hproj₁ hproj₂ hbase₁ hbase₂
    τ σ hlabels IE hIE Fκ hFκ hxy hGalois

end AnabelianGeometry.WeightFiltration
