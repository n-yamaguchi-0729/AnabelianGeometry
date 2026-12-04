/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedModels.OriginalModelClosedCuspDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.ClosedCuspAmbientContraction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveMetabelianBoundaryCommonUnit
public import Nyll.AnabelianGeometry.CuspidalInertia.MarkedClosedCuspWitnessTransport
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedProPBoundaryGaloisEquivariance
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-! # Marked genus-zero peripheral correspondence on the original curves -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open SchemeTheory EtaleFundamentalGroups.Inertia AnabelianGeometry.GeometricFundamentalGroup
open AnabelianGeometry.CuspidalInertia
open ProCGroups ProCGroups.ProC ProCGroups.FiniteStepSolvableQuotients ProCGroups.Abelian
open NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactPeripheralAssemblyKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (f : A →ₜ* B) :
    CompactSpace f.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker f).isClosedEmbedding_subtypeVal.compactSpace

variable (selectPeripheral : Prop → Prop → Prop → Prop)

variable (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
  [Algebra k κ] [IsAlgClosure k κ]

variable
    {C₁ U₁ : Scheme} [IsIntegral C₁] [IsIntegral U₁]
    [CompactSpace U₁] [QuasiSeparatedSpace U₁]
    (c₁ : C₁ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₁] [GeometricallyIntegral c₁]
    (i₁ : U₁ ⟶ C₁) [IsOpenImmersion i₁]
    [IsIntegral (pullback (specMap k κ) (i₁ ≫ c₁))]
    [IsNormalIntegral (pullback (specMap k κ) (i₁ ≫ c₁))]
    [IsLocallyNoetherian (pullback (specMap k κ) (i₁ ≫ c₁))]
    [CompactSpace ↑(pullback (specMap k κ) (i₁ ≫ c₁))]
    {L₁ : Type} [Field L₁] [Algebra κ L₁] [IsCurveOver κ L₁]
    (M₁ : CurveModel κ L₁) (eC₁ : M₁.C ≅ pullback c₁ (specMap k κ))
    (heC₁ : eC₁.hom ≫ pullback.snd c₁ (specMap k κ) = M₁.toBase)
    (j₁ : pullback (specMap k κ) (i₁ ≫ c₁) ⟶ M₁.C)
    [IsOpenImmersion j₁] [QuasiCompact j₁] [QuasiSeparated j₁]
    (hproj₁ : j₁ ≫ eC₁.hom ≫ pullback.fst c₁ (specMap k κ) =
      pullback.snd (specMap k κ) (i₁ ≫ c₁) ≫ i₁)
    (hbase₁ : j₁ ≫ M₁.toBase = pullback.fst (specMap k κ) (i₁ ≫ c₁))
    (Ω₁ : Type) [Field Ω₁] [Algebra (pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
    [IsAlgClosure (pullback (specMap k κ) (i₁ ≫ c₁)).functionField Ω₁]
    [Algebra κ Ω₁] [Algebra k Ω₁] [IsScalarTower k κ Ω₁]

variable
    {C₂ U₂ : Scheme} [IsIntegral C₂] [IsIntegral U₂]
    [CompactSpace U₂] [QuasiSeparatedSpace U₂]
    (c₂ : C₂ ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    (i₂ : U₂ ⟶ C₂) [IsOpenImmersion i₂]
    [IsIntegral (pullback (specMap k κ) (i₂ ≫ c₂))]
    [IsNormalIntegral (pullback (specMap k κ) (i₂ ≫ c₂))]
    [IsLocallyNoetherian (pullback (specMap k κ) (i₂ ≫ c₂))]
    [CompactSpace ↑(pullback (specMap k κ) (i₂ ≫ c₂))]
    {L₂ : Type} [Field L₂] [Algebra κ L₂] [IsCurveOver κ L₂]
    (M₂ : CurveModel κ L₂) (eC₂ : M₂.C ≅ pullback c₂ (specMap k κ))
    (heC₂ : eC₂.hom ≫ pullback.snd c₂ (specMap k κ) = M₂.toBase)
    (j₂ : pullback (specMap k κ) (i₂ ≫ c₂) ⟶ M₂.C)
    [IsOpenImmersion j₂] [QuasiCompact j₂] [QuasiSeparated j₂]
    (hproj₂ : j₂ ≫ eC₂.hom ≫ pullback.fst c₂ (specMap k κ) =
      pullback.snd (specMap k κ) (i₂ ≫ c₂) ≫ i₂)
    (hbase₂ : j₂ ≫ M₂.toBase = pullback.fst (specMap k κ) (i₂ ≫ c₂))
    (Ω₂ : Type) [Field Ω₂] [Algebra (pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
    [IsAlgClosure (pullback (specMap k κ) (i₂ ≫ c₂)).functionField Ω₂]
    [Algebra κ Ω₂] [Algebra k Ω₂] [IsScalarTower k κ Ω₂]

include hbase₁ hbase₂ in
/-- The geometric matching premise and original peripheral conclusion use
the same normalized charts and the same arithmetic marking. -/
def OriginalModelMarkedPeripheralCorrespondence
    (ell : ℕ) [Fact ell.Prime] :
    let Y₁ := pullback (specMap k κ) (i₁ ≫ c₁)
    let u₁ := pullback.snd (specMap k κ) (i₁ ≫ c₁)
    let xi₁ := Y₁.genericExtensionMorphism Ω₁
    let eL₁ := M₁.ffEquiv.trans j₁.functionFieldRingEquivOfIsOpenImmersion
    let : CharZero L₁ := Algebra.charZero_of_charZero (R := κ) (A := L₁)
    let : Algebra L₁ Y₁.functionField := eL₁.toRingHom.toAlgebra
    let : CharZero Y₁.functionField := Algebra.charZero_of_charZero (R := L₁)
      (A := Y₁.functionField)
    let : Algebra L₁ Ω₁ := ((algebraMap Y₁.functionField Ω₁).comp eL₁.toRingHom).toAlgebra
    let : IsScalarTower L₁ Y₁.functionField Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsAlgClosure L₁ Ω₁ := modelFieldChart_isAlgClosure eL₁
    let : IsAlgClosed Ω₁ := IsAlgClosure.isAlgClosed L₁
    let : ∀ v : M₁.openBoundaryPlaces j₁, Algebra v.val.toValuationSubring Ω₁ :=
      fun v => ((algebraMap L₁ Ω₁).comp (algebraMap v.val.toValuationSubring L₁)).toAlgebra
    let : ∀ v : M₁.openBoundaryPlaces j₁, IsScalarTower v.val.toValuationSubring L₁ Ω₁ :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    let Y₂ := pullback (specMap k κ) (i₂ ≫ c₂)
    let u₂ := pullback.snd (specMap k κ) (i₂ ≫ c₂)
    let xi₂ := Y₂.genericExtensionMorphism Ω₂
    let eL₂ := M₂.ffEquiv.trans j₂.functionFieldRingEquivOfIsOpenImmersion
    let : CharZero L₂ := Algebra.charZero_of_charZero (R := κ) (A := L₂)
    let : Algebra L₂ Y₂.functionField := eL₂.toRingHom.toAlgebra
    let : CharZero Y₂.functionField := Algebra.charZero_of_charZero (R := L₂)
      (A := Y₂.functionField)
    let : Algebra L₂ Ω₂ := ((algebraMap Y₂.functionField Ω₂).comp eL₂.toRingHom).toAlgebra
    let : IsScalarTower L₂ Y₂.functionField Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsAlgClosure L₂ Ω₂ := modelFieldChart_isAlgClosure eL₂
    let : IsAlgClosed Ω₂ := IsAlgClosure.isAlgClosed L₂
    let : ∀ v : M₂.openBoundaryPlaces j₂, Algebra v.val.toValuationSubring Ω₂ :=
      fun v => ((algebraMap L₂ Ω₂).comp (algebraMap v.val.toValuationSubring L₂)).toAlgebra
    let : ∀ v : M₂.openBoundaryPlaces j₂, IsScalarTower v.val.toValuationSubring L₂ Ω₂ :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q₁ : ∀ v : M₁.openBoundaryPlaces j₁,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω₁)) (_hQ₁ : ∀ v, (Q₁ v).IsMaximal)
      (Q₂ : ∀ v : M₂.openBoundaryPlaces j₂,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω₂)) (_hQ₂ : ∀ v, (Q₂ v).IsMaximal)
      (_hconst₁ : xi₁ ≫ pullback.fst (specMap k κ) (i₁ ≫ c₁) = ξ κ Ω₁)
      (hactual₁ : (xi₁ ≫ u₁) ≫ (i₁ ≫ c₁) = ξ k Ω₁)
      (_halign₁ : fieldFiberExtensionIso k κ Ω₁ ≪≫ (eqToIso (congrArg fiber hactual₁)).symm =
        ((nonempty_fiber_iso ((xi₁ ≫ u₁) ≫ (i₁ ≫ c₁)) (ξ k κ)).some).symm)
      (_hconst₂ : xi₂ ≫ pullback.fst (specMap k κ) (i₂ ≫ c₂) = ξ κ Ω₂)
      (hactual₂ : (xi₂ ≫ u₂) ≫ (i₂ ≫ c₂) = ξ k Ω₂)
      (_halign₂ : fieldFiberExtensionIso k κ Ω₂ ≪≫ (eqToIso (congrArg fiber hactual₂)).symm =
        ((nonempty_fiber_iso ((xi₂ ≫ u₂) ≫ (i₂ ≫ c₂)) (ξ k κ)).some).symm),
    let hj₁ := j₁.denseRange_of_isOpenImmersion
    let hfield₁ : algebraMap L₁ Y₁.functionField =
      (j₁.functionFieldMap hj₁).comp M₁.ffEquiv.toRingHom := rfl
    let : IsScalarTower κ L₁ Ω₁ :=
      modelFieldChart_coefficient_scalarTower M₁ j₁ hj₁ hfield₁ _ hbase₁ _hconst₁
    let : ∀ v : M₁.openBoundaryPlaces j₁, IsScalarTower κ v.val.toValuationSubring Ω₁ :=
      fun v => IsScalarTower.to₁₂₄ κ v.val.toValuationSubring L₁ Ω₁
    let hj₂ := j₂.denseRange_of_isOpenImmersion
    let hfield₂ : algebraMap L₂ Y₂.functionField =
      (j₂.functionFieldMap hj₂).comp M₂.ffEquiv.toRingHom := rfl
    let : IsScalarTower κ L₂ Ω₂ :=
      modelFieldChart_coefficient_scalarTower M₂ j₂ hj₂ hfield₂ _ hbase₂ _hconst₂
    let : ∀ v : M₂.openBoundaryPlaces j₂, IsScalarTower κ v.val.toValuationSubring Ω₂ :=
      fun v => IsScalarTower.to₁₂₄ κ v.val.toValuationSubring L₂ Ω₂
    let q₁ := arithmeticFundamentalGroupHom k κ (i₁ ≫ c₁) (xi₁ ≫ u₁)
    let r₁ := arithmeticProPMetabelianProjection ell q₁
    let q₂ := arithmeticFundamentalGroupHom k κ (i₂ ≫ c₂) (xi₂ ≫ u₂)
    let r₂ := arithmeticProPMetabelianProjection ell q₂
    ∀ (Φ : ArithmeticProPMetabelianQuotient ell q₁ ≃ₜ* ArithmeticProPMetabelianQuotient ell q₂)
      (_hΦ : ∀ γ, r₂ (Φ γ) = r₁ γ),
    Prop := by
  intro Y₁ u₁ xi₁ eL₁ cL₁ aLY₁ cY₁ aLO₁ tLYO₁ clL₁ clO₁ aVO₁ tVLO₁
    Y₂ u₂ xi₂ eL₂ cL₂ aLY₂ cY₂ aLO₂ tLYO₂ clL₂ clO₂ aVO₂ tVLO₂
    Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂
    hj₁ hfield₁ tKLO₁ tKVO₁ hj₂ hfield₂ tKLO₂ tKVO₂ q₁ r₁ q₂ r₂ Φ hΦ
  exact
    let E₁ := geometricProPMetabelianKernelEquiv k κ U₁ (i₁ ≫ c₁) xi₁ ell
    let ι₁ := r₁.toMonoidHom.ker.subtype.comp E₁.toMonoidHom
    let G₁ := Aut (fiber xi₁)
    let P₁ := G₁ ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G₁
    let π₁ : G₁ →ₜ* P₁ := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) G₁)
    let μ₁ := proPMetabelianMk ell G₁
    let J₁ := fun v : M₁.openBoundaryPlaces j₁ =>
      (genericPlaceInertia Y₁ v.val (Q₁ v)).map μ₁.toMonoidHom
    let I₁ := fun v : M₁.openBoundaryPlaces j₁ => (J₁ v).map ι₁
    let B₁ := fun v : M₁.openBoundaryPlaces j₁ =>
      (genericPlaceInertia Y₁ v.val (Q₁ v)).map
        ((TopologicalAbelianization.mkₜ P₁).comp π₁).toMonoidHom
    let b₁ := fun v : M₁.openBoundaryPlaces j₁ =>
      (curveMetabelianBoundaryParameter M₁ j₁ hj₁ hfield₁ Q₁ ell v).val
    let E₂ := geometricProPMetabelianKernelEquiv k κ U₂ (i₂ ≫ c₂) xi₂ ell
    let ι₂ := r₂.toMonoidHom.ker.subtype.comp E₂.toMonoidHom
    let G₂ := Aut (fiber xi₂)
    let P₂ := G₂ ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G₂
    let π₂ : G₂ →ₜ* P₂ := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) G₂)
    let μ₂ := proPMetabelianMk ell G₂
    let J₂ := fun v : M₂.openBoundaryPlaces j₂ =>
      (genericPlaceInertia Y₂ v.val (Q₂ v)).map μ₂.toMonoidHom
    let I₂ := fun v : M₂.openBoundaryPlaces j₂ => (J₂ v).map ι₂
    let B₂ := fun v : M₂.openBoundaryPlaces j₂ =>
      (genericPlaceInertia Y₂ v.val (Q₂ v)).map
        ((TopologicalAbelianization.mkₜ P₂).comp π₂).toMonoidHom
    let b₂ := fun v : M₂.openBoundaryPlaces j₂ =>
      (curveMetabelianBoundaryParameter M₂ j₂ hj₂ hfield₂ Q₂ ell v).val
    let eΔ := (E₁.trans
      (kernelContinuousMulEquiv Φ r₁.toMonoidHom r₂.toMonoidHom hΦ)).trans E₂.symm
    let α := metabelianInducedAbelianEquiv eΔ
    let T := (primeToRootsSystem κ κ).inverseLimit
    let R := T ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) T
    let F₁ := C₁.functionField
    let : Algebra k F₁ := (baseToFunctionField c₁).toAlgebra
    let : CharZero F₁ := Algebra.charZero_of_charZero (R := k) (A := F₁)
    let : Algebra F₁ L₁ := (M₁.constantBaseEmbedding c₁ eC₁).toAlgebra
    let : Algebra F₁ Ω₁ := ((algebraMap L₁ Ω₁).comp (algebraMap F₁ L₁)).toAlgebra
    let : IsAlgClosure F₁ Ω₁ := M₁.isAlgClosure_constantBaseEmbedding c₁ eC₁ heC₁ Ω₁
    let zx₁ := fun v : M₁.openBoundaryPlaces j₁ => M₁.pointEquivPlace.symm v.val
    let fC₁ := eC₁.hom ≫ pullback.fst c₁ (specMap k κ)
    let A₁ := fun v => C₁.presheaf.stalk (fC₁ ((zx₁ v).val (IsLocalRing.closedPoint κ)))
    let : ∀ v, Algebra (A₁ v) Ω₁ :=
      fun v => ((algebraMap F₁ Ω₁).comp (algebraMap (A₁ v) F₁)).toAlgebra
    let : ∀ v, IsScalarTower (A₁ v) F₁ Ω₁ :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    let jgeom₁ := Y₁.functionFieldChartPoint eL₁
    let jarith₁ := U₁.functionFieldChartPoint
      ((RingEquiv.refl F₁).trans i₁.functionFieldRingEquivOfIsOpenImmersion)
    let hchart₁ : xi₁ ≫ 𝟙 Y₁ = ξ L₁ Ω₁ ≫ jgeom₁ :=
      Scheme.functionFieldChartPoint_hchartpoint Y₁ eL₁
    let hpoint₁ : (ξ L₁ Ω₁ ≫ jgeom₁) ≫ u₁ = ξ F₁ Ω₁ ≫ jarith₁ :=
      (M₁.constantBaseEmbedding_openChart_ambient c₁ eC₁ i₁ j₁ u₁ hproj₁ heC₁ Ω₁).1
    let hchartPoint₁ : xi₁ ≫ u₁ = ξ F₁ Ω₁ ≫ jarith₁ :=
      (congrArg (fun t => t ≫ u₁) ((Category.comp_id xi₁).symm.trans hchart₁)).trans hpoint₁
    let t₁ := pointedFundamentalGroupHom (𝟙 U₁) (ξ F₁ Ω₁ ≫ jarith₁) (xi₁ ≫ u₁)
      ((Category.comp_id (ξ F₁ Ω₁ ≫ jarith₁)).trans hchartPoint₁.symm)
    let ρ₁ := (arithmeticProPMetabelianMk ell q₁).toMonoidHom.comp t₁.toMonoidHom
    let d₁ := ρ₁.comp (fieldSourceAbsoluteGaloisHom F₁ Ω₁ jarith₁).toMonoidHom
    let D₁ := fun (v : M₁.openBoundaryPlaces j₁) (Qa : Ideal (normalizationCommAlgCat (A₁ v) Ω₁)) =>
      (d₁.comp (normalizationDecompositionInclusion (A₁ v) F₁ Ω₁ Qa)).range
    let F₂ := C₂.functionField
    let : Algebra k F₂ := (baseToFunctionField c₂).toAlgebra
    let : CharZero F₂ := Algebra.charZero_of_charZero (R := k) (A := F₂)
    let : Algebra F₂ L₂ := (M₂.constantBaseEmbedding c₂ eC₂).toAlgebra
    let : Algebra F₂ Ω₂ := ((algebraMap L₂ Ω₂).comp (algebraMap F₂ L₂)).toAlgebra
    let : IsAlgClosure F₂ Ω₂ := M₂.isAlgClosure_constantBaseEmbedding c₂ eC₂ heC₂ Ω₂
    let zx₂ := fun v : M₂.openBoundaryPlaces j₂ => M₂.pointEquivPlace.symm v.val
    let fC₂ := eC₂.hom ≫ pullback.fst c₂ (specMap k κ)
    let A₂ := fun v => C₂.presheaf.stalk (fC₂ ((zx₂ v).val (IsLocalRing.closedPoint κ)))
    let : ∀ v, Algebra (A₂ v) Ω₂ :=
      fun v => ((algebraMap F₂ Ω₂).comp (algebraMap (A₂ v) F₂)).toAlgebra
    let : ∀ v, IsScalarTower (A₂ v) F₂ Ω₂ :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    let jgeom₂ := Y₂.functionFieldChartPoint eL₂
    let jarith₂ := U₂.functionFieldChartPoint
      ((RingEquiv.refl F₂).trans i₂.functionFieldRingEquivOfIsOpenImmersion)
    let hchart₂ : xi₂ ≫ 𝟙 Y₂ = ξ L₂ Ω₂ ≫ jgeom₂ :=
      Scheme.functionFieldChartPoint_hchartpoint Y₂ eL₂
    let hpoint₂ : (ξ L₂ Ω₂ ≫ jgeom₂) ≫ u₂ = ξ F₂ Ω₂ ≫ jarith₂ :=
      (M₂.constantBaseEmbedding_openChart_ambient c₂ eC₂ i₂ j₂ u₂ hproj₂ heC₂ Ω₂).1
    let hchartPoint₂ : xi₂ ≫ u₂ = ξ F₂ Ω₂ ≫ jarith₂ :=
      (congrArg (fun t => t ≫ u₂) ((Category.comp_id xi₂).symm.trans hchart₂)).trans hpoint₂
    let t₂ := pointedFundamentalGroupHom (𝟙 U₂) (ξ F₂ Ω₂ ≫ jarith₂) (xi₂ ≫ u₂)
      ((Category.comp_id (ξ F₂ Ω₂ ≫ jarith₂)).trans hchartPoint₂.symm)
    let ρ₂ := (arithmeticProPMetabelianMk ell q₂).toMonoidHom.comp t₂.toMonoidHom
    let d₂ := ρ₂.comp (fieldSourceAbsoluteGaloisHom F₂ Ω₂ jarith₂).toMonoidHom
    let D₂ := fun (v : M₂.openBoundaryPlaces j₂) (Qa : Ideal (normalizationCommAlgCat (A₂ v) Ω₂)) =>
      (d₂.comp (normalizationDecompositionInclusion (A₂ v) F₂ Ω₂ Qa)).range
    let primary (τ : M₁.openBoundaryPlaces j₁ ≃ M₂.openBoundaryPlaces j₂) : Prop :=
      ∀ v, (B₁ v).map α.toMonoidHom = B₂ (τ v)
    let galois (τ : M₁.openBoundaryPlaces j₁ ≃ M₂.openBoundaryPlaces j₂) : Prop :=
      ∀ σ : κ ≃ₐ[k] κ,
        ∃ (θ₁ : M₁.C ≅ M₁.C) (θ₂ : M₂.C ≅ M₂.C)
          (g₁ : SemilinearAut κ L₁) (g₂ : SemilinearAut κ L₂),
        (θ₁.hom ≫ eC₁.hom ≫ pullback.fst c₁ (specMap k κ) =
            eC₁.hom ≫ pullback.fst c₁ (specMap k κ) ∧
          θ₁.hom ≫ M₁.toBase = M₁.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
          SemilinearAut.baseAut g₁ = σ.toRingEquiv ∧
          ∀ z w : SchemeHomOver (𝟙 (Spec (.of κ))) M₁.toBase,
            w.val ≫ θ₁.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z.val →
              M₁.pointEquivPlace w = g₁ • M₁.pointEquivPlace z) ∧
        (θ₂.hom ≫ eC₂.hom ≫ pullback.fst c₂ (specMap k κ) =
            eC₂.hom ≫ pullback.fst c₂ (specMap k κ) ∧
          θ₂.hom ≫ M₂.toBase = M₂.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
          SemilinearAut.baseAut g₂ = σ.toRingEquiv ∧
          ∀ z w : SchemeHomOver (𝟙 (Spec (.of κ))) M₂.toBase,
            w.val ≫ θ₂.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z.val →
              M₂.pointEquivPlace w = g₂ • M₂.pointEquivPlace z) ∧
        ∃ (hS₁ : ∀ p : Place κ L₁,
              p ∈ M₁.openBoundaryPlaces j₁ ↔ g₁ • p ∈ M₁.openBoundaryPlaces j₁)
          (hS₂ : ∀ p : Place κ L₂,
              p ∈ M₂.openBoundaryPlaces j₂ ↔ g₂ • p ∈ M₂.openBoundaryPlaces j₂),
          ∀ v : M₁.openBoundaryPlaces j₁,
            τ ⟨g₁ • v.val, (hS₁ v.val).mp v.property⟩ =
              ⟨g₂ • (τ v).val, (hS₂ (τ v).val).mp (τ v).property⟩
    selectPeripheral
      (∃ τ : M₁.openBoundaryPlaces j₁ ≃ M₂.openBoundaryPlaces j₂,
        ∀ v, ∃ a : MaxSolvQuot P₂ 2,
          ((J₁ v).map eΔ.toMonoidHom).map (MulAut.conj a).toMonoidHom = J₂ (τ v))
      (∃ (τ : M₁.openBoundaryPlaces j₁ ≃ M₂.openBoundaryPlaces j₂)
        (e : Multiplicative ℤ_[ell] ≃ₜ* R) (unit : ℤ_[ell]ˣ),
          primary τ ∧ galois τ ∧
          ∀ v : M₁.openBoundaryPlaces j₁, ∃ a : MaxSolvQuot P₂ 2,
            ((J₁ v).map eΔ.toMonoidHom).map (MulAut.conj a).toMonoidHom = J₂ (τ v) ∧
            ∀ t : ℤ_[ell], MulAut.conj a (eΔ (b₁ v (e (Multiplicative.ofAdd t)))) =
              b₂ (τ v) (e (Multiplicative.ofAdd (unit.val * t))))
      (∃ (τ : M₁.openBoundaryPlaces j₁ ≃ M₂.openBoundaryPlaces j₂)
        (e : Multiplicative ℤ_[ell] ≃ₜ* R) (unit : ℤ_[ell]ˣ),
          primary τ ∧ galois τ ∧
          ∀ v : M₁.openBoundaryPlaces j₁, ∃ (a : MaxSolvQuot P₂ 2)
            (Qa₁ : Ideal (normalizationCommAlgCat (A₁ v) Ω₁))
            (Qa₂ : Ideal (normalizationCommAlgCat (A₂ (τ v)) Ω₂)),
            Qa₁.IsMaximal ∧ Qa₂.IsMaximal ∧
            NormalizationPrimeContractsAlongAmbient Qa₁ (Q₁ v) ∧
            NormalizationPrimeContractsAlongAmbient Qa₂ (Q₂ (τ v)) ∧
            ((I₁ v).map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom = I₂ (τ v) ∧
            ((D₁ v Qa₁).map Φ.toMonoidHom).map (MulAut.conj (ι₂ a)).toMonoidHom = D₂ (τ v) Qa₂ ∧
            ∀ t : ℤ_[ell],
              MulAut.conj (ι₂ a) (Φ (ι₁ (b₁ v (e (Multiplicative.ofAdd t))))) =
                ι₂ (b₂ (τ v) (e (Multiplicative.ofAdd (unit.val * t)))))

/-- The full original-model peripheral correspondence, with the literal
Galois action, original arithmetic decompositions, and common inertia unit. -/
abbrev OriginalModelMarkedPeripheralOutput :=
  OriginalModelMarkedPeripheralCorrespondence (fun _ _ correspondence => correspondence)

/-- The geometric inertia-subgroup matching for the same original models. -/
abbrev OriginalModelMarkedPeripheralInput :=
  OriginalModelMarkedPeripheralCorrespondence (fun matching _ _ => matching)

/-- The original peripheral correspondence for arbitrary normalization
primes and any aligned marked isomorphism on the two fixed charts. -/
def OriginalModelMarkedPeripheralAllOutput (ell : ℕ) [Fact ell.Prime] : Prop :=
  ∀ Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂ Φ hΦ,
    OriginalModelMarkedPeripheralOutput
      k κ c₁ i₁ M₁ eC₁ heC₁ j₁ hproj₁ hbase₁ Ω₁
      c₂ i₂ M₂ eC₂ heC₂ j₂ hproj₂ hbase₂ Ω₂ ell
      Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂ Φ hΦ

omit [SmoothOfRelativeDimension 1 c₁]
  [IsNormalIntegral (pullback (specMap k κ) (i₁ ≫ c₁))]
  [IsLocallyNoetherian (pullback (specMap k κ) (i₁ ≫ c₁))]
  [QuasiCompact j₁] [QuasiSeparated j₁] [SmoothOfRelativeDimension 1 c₂]
  [IsNormalIntegral (pullback (specMap k κ) (i₂ ≫ c₂))]
  [IsLocallyNoetherian (pullback (specMap k κ) (i₂ ≫ c₂))]
  [QuasiCompact j₂] [QuasiSeparated j₂] in
include hbase₁ hbase₂ in
private theorem originalModel_markedPeripheralGeometry_of_inertia
    (hthree₁ : 3 ≤ Nat.card (M₁.openBoundaryPlaces j₁))
    (hthree₂ : 3 ≤ Nat.card (M₂.openBoundaryPlaces j₂))
    (ell : ℕ) [Fact ell.Prime] :
    let Y₁ := pullback (specMap k κ) (i₁ ≫ c₁)
    let u₁ := pullback.snd (specMap k κ) (i₁ ≫ c₁)
    let xi₁ := Y₁.genericExtensionMorphism Ω₁
    let eL₁ := M₁.ffEquiv.trans j₁.functionFieldRingEquivOfIsOpenImmersion
    let : CharZero L₁ := Algebra.charZero_of_charZero (R := κ) (A := L₁)
    let : Algebra L₁ Y₁.functionField := eL₁.toRingHom.toAlgebra
    let : CharZero Y₁.functionField := Algebra.charZero_of_charZero (R := L₁)
      (A := Y₁.functionField)
    let : Algebra L₁ Ω₁ := ((algebraMap Y₁.functionField Ω₁).comp eL₁.toRingHom).toAlgebra
    let : IsScalarTower L₁ Y₁.functionField Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsAlgClosure L₁ Ω₁ := modelFieldChart_isAlgClosure eL₁
    let : IsAlgClosed Ω₁ := IsAlgClosure.isAlgClosed L₁
    let : ∀ v : M₁.openBoundaryPlaces j₁, Algebra v.val.toValuationSubring Ω₁ :=
      fun v => ((algebraMap L₁ Ω₁).comp (algebraMap v.val.toValuationSubring L₁)).toAlgebra
    let : ∀ v : M₁.openBoundaryPlaces j₁, IsScalarTower v.val.toValuationSubring L₁ Ω₁ :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    let Y₂ := pullback (specMap k κ) (i₂ ≫ c₂)
    let u₂ := pullback.snd (specMap k κ) (i₂ ≫ c₂)
    let xi₂ := Y₂.genericExtensionMorphism Ω₂
    let eL₂ := M₂.ffEquiv.trans j₂.functionFieldRingEquivOfIsOpenImmersion
    let : CharZero L₂ := Algebra.charZero_of_charZero (R := κ) (A := L₂)
    let : Algebra L₂ Y₂.functionField := eL₂.toRingHom.toAlgebra
    let : CharZero Y₂.functionField := Algebra.charZero_of_charZero (R := L₂)
      (A := Y₂.functionField)
    let : Algebra L₂ Ω₂ := ((algebraMap Y₂.functionField Ω₂).comp eL₂.toRingHom).toAlgebra
    let : IsScalarTower L₂ Y₂.functionField Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsAlgClosure L₂ Ω₂ := modelFieldChart_isAlgClosure eL₂
    let : IsAlgClosed Ω₂ := IsAlgClosure.isAlgClosed L₂
    let : ∀ v : M₂.openBoundaryPlaces j₂, Algebra v.val.toValuationSubring Ω₂ :=
      fun v => ((algebraMap L₂ Ω₂).comp (algebraMap v.val.toValuationSubring L₂)).toAlgebra
    let : ∀ v : M₂.openBoundaryPlaces j₂, IsScalarTower v.val.toValuationSubring L₂ Ω₂ :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q₁ : ∀ v : M₁.openBoundaryPlaces j₁,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω₁)) (_hQ₁ : ∀ v, (Q₁ v).IsMaximal)
      (Q₂ : ∀ v : M₂.openBoundaryPlaces j₂,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω₂)) (_hQ₂ : ∀ v, (Q₂ v).IsMaximal)
      (_hconst₁ : xi₁ ≫ pullback.fst (specMap k κ) (i₁ ≫ c₁) = ξ κ Ω₁)
      (hactual₁ : (xi₁ ≫ u₁) ≫ (i₁ ≫ c₁) = ξ k Ω₁)
      (_halign₁ : fieldFiberExtensionIso k κ Ω₁ ≪≫ (eqToIso (congrArg fiber hactual₁)).symm =
        ((nonempty_fiber_iso ((xi₁ ≫ u₁) ≫ (i₁ ≫ c₁)) (ξ k κ)).some).symm)
      (_hconst₂ : xi₂ ≫ pullback.fst (specMap k κ) (i₂ ≫ c₂) = ξ κ Ω₂)
      (hactual₂ : (xi₂ ≫ u₂) ≫ (i₂ ≫ c₂) = ξ k Ω₂)
      (_halign₂ : fieldFiberExtensionIso k κ Ω₂ ≪≫ (eqToIso (congrArg fiber hactual₂)).symm =
        ((nonempty_fiber_iso ((xi₂ ≫ u₂) ≫ (i₂ ≫ c₂)) (ξ k κ)).some).symm),
    let hj₁ := j₁.denseRange_of_isOpenImmersion
    let hfield₁ : algebraMap L₁ Y₁.functionField =
      (j₁.functionFieldMap hj₁).comp M₁.ffEquiv.toRingHom := rfl
    let : IsScalarTower κ L₁ Ω₁ :=
      modelFieldChart_coefficient_scalarTower M₁ j₁ hj₁ hfield₁ _ hbase₁ _hconst₁
    let : ∀ v : M₁.openBoundaryPlaces j₁, IsScalarTower κ v.val.toValuationSubring Ω₁ :=
      fun v => IsScalarTower.to₁₂₄ κ v.val.toValuationSubring L₁ Ω₁
    let hj₂ := j₂.denseRange_of_isOpenImmersion
    let hfield₂ : algebraMap L₂ Y₂.functionField =
      (j₂.functionFieldMap hj₂).comp M₂.ffEquiv.toRingHom := rfl
    let : IsScalarTower κ L₂ Ω₂ :=
      modelFieldChart_coefficient_scalarTower M₂ j₂ hj₂ hfield₂ _ hbase₂ _hconst₂
    let : ∀ v : M₂.openBoundaryPlaces j₂, IsScalarTower κ v.val.toValuationSubring Ω₂ :=
      fun v => IsScalarTower.to₁₂₄ κ v.val.toValuationSubring L₂ Ω₂
    let q₁ := arithmeticFundamentalGroupHom k κ (i₁ ≫ c₁) (xi₁ ≫ u₁)
    let r₁ := arithmeticProPMetabelianProjection ell q₁
    let q₂ := arithmeticFundamentalGroupHom k κ (i₂ ≫ c₂) (xi₂ ≫ u₂)
    let r₂ := arithmeticProPMetabelianProjection ell q₂
    ∀ (Φ : ArithmeticProPMetabelianQuotient ell q₁ ≃ₜ* ArithmeticProPMetabelianQuotient ell q₂)
      (hΦ : ∀ γ, r₂ (Φ γ) = r₁ γ),
    OriginalModelMarkedPeripheralCorrespondence
      (fun matching geometry _ => matching → geometry)
      k κ c₁ i₁ M₁ eC₁ heC₁ j₁ hproj₁ hbase₁ Ω₁
      c₂ i₂ M₂ eC₂ heC₂ j₂ hproj₂ hbase₂ Ω₂ ell
      Q₁ _hQ₁ Q₂ _hQ₂ _hconst₁ hactual₁ _halign₁ _hconst₂ hactual₂ _halign₂ Φ hΦ := by
  intro Y₁ u₁ xi₁ eL₁ cL₁ aLY₁ cY₁ aLO₁ tLYO₁ clL₁ clO₁ aVO₁ tVLO₁
    Y₂ u₂ xi₂ eL₂ cL₂ aLY₂ cY₂ aLO₂ tLYO₂ clL₂ clO₂ aVO₂ tVLO₂
    Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂
    hj₁ hfield₁ tKLO₁ tKVO₁ hj₂ hfield₂ tKLO₂ tKVO₂ q₁ r₁ q₂ r₂ Φ hΦ
  unfold OriginalModelMarkedPeripheralCorrespondence
  intro
    E₁ ι₁ G₁ P₁ π₁ μ₁ J₁ I₁ B₁ b₁
    E₂ ι₂ G₂ P₂ π₂ μ₂ J₂ I₂ B₂ b₂
    eΔ α T R F₁ akF₁ czF₁ aFL₁ aFO₁ clF₁ zx₁ fC₁ A₁ aAO₁ tAFO₁
    jgeom₁ jarith₁ hchart₁ hpoint₁ hchartPoint₁ t₁ ρ₁ d₁ D₁
    F₂ akF₂ czF₂ aFL₂ aFO₂ clF₂ zx₂ fC₂ A₂ aAO₂ tAFO₂
    jgeom₂ jarith₂ hchart₂ hpoint₂ hchartPoint₂ t₂ ρ₂ d₂ D₂ primary galois hmatch
  obtain ⟨τ, hsource⟩ := hmatch
  have : Finite (M₁.openBoundaryPlaces j₁) := M₁.openBoundaryPlaces_finite j₁
  have : Finite (M₂.openBoundaryPlaces j₂) := M₂.openBoundaryPlaces_finite j₂
  have : Nontrivial (M₁.openBoundaryPlaces j₁) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial (M₂.openBoundaryPlaces j₂) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨hτ, e, unit, hunit⟩ := actual_curve_metabelianBoundary_common_unit
    M₁ j₁ hj₁ hfield₁ Q₁ M₂ j₂ hj₂ hfield₂ Q₂ ell eΔ τ b₁ b₂
    (fun _ => rfl) (fun _ => rfl) hsource
  refine ⟨τ, e, unit, hτ, ?_, hunit⟩
  exact markedProP_boundary_correspondence_galois_equivariance_of_alignedComparison
    k κ c₁ i₁ M₁ eC₁ heC₁ j₁ hj₁ hproj₁ hbase₁ hfield₁ Q₁
    c₂ i₂ M₂ eC₂ heC₂ j₂ hj₂ hproj₂ hbase₂ hfield₂ Q₂
    hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂ hthree₂ ell Φ hΦ τ hτ

include hbase₁ hbase₂ in
private theorem originalModel_markedPeripheral_of_geometry
    (hthree₁ : 3 ≤ Nat.card (M₁.openBoundaryPlaces j₁))
    (hthree₂ : 3 ≤ Nat.card (M₂.openBoundaryPlaces j₂))
    (ell : ℕ) [Fact ell.Prime] :
    let Y₁ := pullback (specMap k κ) (i₁ ≫ c₁)
    let u₁ := pullback.snd (specMap k κ) (i₁ ≫ c₁)
    let xi₁ := Y₁.genericExtensionMorphism Ω₁
    let eL₁ := M₁.ffEquiv.trans j₁.functionFieldRingEquivOfIsOpenImmersion
    let : CharZero L₁ := Algebra.charZero_of_charZero (R := κ) (A := L₁)
    let : Algebra L₁ Y₁.functionField := eL₁.toRingHom.toAlgebra
    let : CharZero Y₁.functionField := Algebra.charZero_of_charZero (R := L₁)
      (A := Y₁.functionField)
    let : Algebra L₁ Ω₁ := ((algebraMap Y₁.functionField Ω₁).comp eL₁.toRingHom).toAlgebra
    let : IsScalarTower L₁ Y₁.functionField Ω₁ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsAlgClosure L₁ Ω₁ := modelFieldChart_isAlgClosure eL₁
    let : IsAlgClosed Ω₁ := IsAlgClosure.isAlgClosed L₁
    let : ∀ v : M₁.openBoundaryPlaces j₁, Algebra v.val.toValuationSubring Ω₁ :=
      fun v => ((algebraMap L₁ Ω₁).comp (algebraMap v.val.toValuationSubring L₁)).toAlgebra
    let : ∀ v : M₁.openBoundaryPlaces j₁, IsScalarTower v.val.toValuationSubring L₁ Ω₁ :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    let Y₂ := pullback (specMap k κ) (i₂ ≫ c₂)
    let u₂ := pullback.snd (specMap k κ) (i₂ ≫ c₂)
    let xi₂ := Y₂.genericExtensionMorphism Ω₂
    let eL₂ := M₂.ffEquiv.trans j₂.functionFieldRingEquivOfIsOpenImmersion
    let : CharZero L₂ := Algebra.charZero_of_charZero (R := κ) (A := L₂)
    let : Algebra L₂ Y₂.functionField := eL₂.toRingHom.toAlgebra
    let : CharZero Y₂.functionField := Algebra.charZero_of_charZero (R := L₂)
      (A := Y₂.functionField)
    let : Algebra L₂ Ω₂ := ((algebraMap Y₂.functionField Ω₂).comp eL₂.toRingHom).toAlgebra
    let : IsScalarTower L₂ Y₂.functionField Ω₂ := IsScalarTower.of_algebraMap_eq' rfl
    let : IsAlgClosure L₂ Ω₂ := modelFieldChart_isAlgClosure eL₂
    let : IsAlgClosed Ω₂ := IsAlgClosure.isAlgClosed L₂
    let : ∀ v : M₂.openBoundaryPlaces j₂, Algebra v.val.toValuationSubring Ω₂ :=
      fun v => ((algebraMap L₂ Ω₂).comp (algebraMap v.val.toValuationSubring L₂)).toAlgebra
    let : ∀ v : M₂.openBoundaryPlaces j₂, IsScalarTower v.val.toValuationSubring L₂ Ω₂ :=
      fun _ => IsScalarTower.of_algebraMap_eq' rfl
    ∀ (Q₁ : ∀ v : M₁.openBoundaryPlaces j₁,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω₁)) (_hQ₁ : ∀ v, (Q₁ v).IsMaximal)
      (Q₂ : ∀ v : M₂.openBoundaryPlaces j₂,
      Ideal (normalizationCommAlgCat v.val.toValuationSubring Ω₂)) (_hQ₂ : ∀ v, (Q₂ v).IsMaximal)
      (_hconst₁ : xi₁ ≫ pullback.fst (specMap k κ) (i₁ ≫ c₁) = ξ κ Ω₁)
      (hactual₁ : (xi₁ ≫ u₁) ≫ (i₁ ≫ c₁) = ξ k Ω₁)
      (_halign₁ : fieldFiberExtensionIso k κ Ω₁ ≪≫ (eqToIso (congrArg fiber hactual₁)).symm =
        ((nonempty_fiber_iso ((xi₁ ≫ u₁) ≫ (i₁ ≫ c₁)) (ξ k κ)).some).symm)
      (_hconst₂ : xi₂ ≫ pullback.fst (specMap k κ) (i₂ ≫ c₂) = ξ κ Ω₂)
      (hactual₂ : (xi₂ ≫ u₂) ≫ (i₂ ≫ c₂) = ξ k Ω₂)
      (_halign₂ : fieldFiberExtensionIso k κ Ω₂ ≪≫ (eqToIso (congrArg fiber hactual₂)).symm =
        ((nonempty_fiber_iso ((xi₂ ≫ u₂) ≫ (i₂ ≫ c₂)) (ξ k κ)).some).symm),
    let hj₁ := j₁.denseRange_of_isOpenImmersion
    let hfield₁ : algebraMap L₁ Y₁.functionField =
      (j₁.functionFieldMap hj₁).comp M₁.ffEquiv.toRingHom := rfl
    let : IsScalarTower κ L₁ Ω₁ :=
      modelFieldChart_coefficient_scalarTower M₁ j₁ hj₁ hfield₁ _ hbase₁ _hconst₁
    let : ∀ v : M₁.openBoundaryPlaces j₁, IsScalarTower κ v.val.toValuationSubring Ω₁ :=
      fun v => IsScalarTower.to₁₂₄ κ v.val.toValuationSubring L₁ Ω₁
    let hj₂ := j₂.denseRange_of_isOpenImmersion
    let hfield₂ : algebraMap L₂ Y₂.functionField =
      (j₂.functionFieldMap hj₂).comp M₂.ffEquiv.toRingHom := rfl
    let : IsScalarTower κ L₂ Ω₂ :=
      modelFieldChart_coefficient_scalarTower M₂ j₂ hj₂ hfield₂ _ hbase₂ _hconst₂
    let : ∀ v : M₂.openBoundaryPlaces j₂, IsScalarTower κ v.val.toValuationSubring Ω₂ :=
      fun v => IsScalarTower.to₁₂₄ κ v.val.toValuationSubring L₂ Ω₂
    let q₁ := arithmeticFundamentalGroupHom k κ (i₁ ≫ c₁) (xi₁ ≫ u₁)
    let r₁ := arithmeticProPMetabelianProjection ell q₁
    let q₂ := arithmeticFundamentalGroupHom k κ (i₂ ≫ c₂) (xi₂ ≫ u₂)
    let r₂ := arithmeticProPMetabelianProjection ell q₂
    ∀ (Φ : ArithmeticProPMetabelianQuotient ell q₁ ≃ₜ* ArithmeticProPMetabelianQuotient ell q₂)
      (hΦ : ∀ γ, r₂ (Φ γ) = r₁ γ),
    OriginalModelMarkedPeripheralCorrespondence
      (fun _ geometry correspondence => geometry → correspondence)
      k κ c₁ i₁ M₁ eC₁ heC₁ j₁ hproj₁ hbase₁ Ω₁
      c₂ i₂ M₂ eC₂ heC₂ j₂ hproj₂ hbase₂ Ω₂ ell
      Q₁ _hQ₁ Q₂ _hQ₂ _hconst₁ hactual₁ _halign₁ _hconst₂ hactual₂ _halign₂ Φ hΦ := by
  intro Y₁ u₁ xi₁ eL₁ cL₁ aLY₁ cY₁ aLO₁ tLYO₁ clL₁ clO₁ aVO₁ tVLO₁
    Y₂ u₂ xi₂ eL₂ cL₂ aLY₂ cY₂ aLO₂ tLYO₂ clL₂ clO₂ aVO₂ tVLO₂
    Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂
    hj₁ hfield₁ tKLO₁ tKVO₁ hj₂ hfield₂ tKLO₂ tKVO₂ q₁ r₁ q₂ r₂ Φ hΦ
  unfold OriginalModelMarkedPeripheralCorrespondence
  intro
    E₁ ι₁ G₁ P₁ π₁ μ₁ J₁ I₁ B₁ b₁
    E₂ ι₂ G₂ P₂ π₂ μ₂ J₂ I₂ B₂ b₂
    eΔ α T R F₁ akF₁ czF₁ aFL₁ aFO₁ clF₁ zx₁ fC₁ A₁ aAO₁ tAFO₁
    jgeom₁ jarith₁ hchart₁ hpoint₁ hchartPoint₁ t₁ ρ₁ d₁ D₁
    F₂ akF₂ czF₂ aFL₂ aFO₂ clF₂ zx₂ fC₂ A₂ aAO₂ tAFO₂
    jgeom₂ jarith₂ hchart₂ hpoint₂ hchartPoint₂ t₂ ρ₂ d₂ D₂ primary galois hcommon
  obtain ⟨τ, e, unit, hτ, hAction, hunit⟩ := hcommon
  refine ⟨τ, e, unit, hτ, hAction, ?_⟩
  intro v
  let w := τ v
  obtain ⟨a, hgeom, ha⟩ := hunit v
  let S₁ := Ideal (normalizationCommAlgCat (A₁ v) Ω₁)
  let S₂ := Ideal (normalizationCommAlgCat (A₂ w) Ω₂)
  let valid₁ : S₁ → Prop := fun Qa => Qa.IsMaximal
  let valid₂ : S₂ → Prop := fun Qa => Qa.IsMaximal
  let contracts₁ : S₁ → Prop := fun Qa => NormalizationPrimeContractsAlongAmbient Qa (Q₁ v)
  let contracts₂ : S₂ → Prop := fun Qa => NormalizationPrimeContractsAlongAmbient Qa (Q₂ w)
  let p₁ (t : ℤ_[ell]) := b₁ v (e (Multiplicative.ofAdd t))
  let p₂ (t : ℤ_[ell]) := b₂ w (e (Multiplicative.ofAdd (unit.val * t)))
  have hp (t : ℤ_[ell]) : MulAut.conj a (eΔ (p₁ t)) = p₂ t := ha t
  refine ⟨a, ?_⟩
  refine markedKernel_closedCusp_transport_of_exists r₁.toMonoidHom r₂.toMonoidHom Φ hΦ E₁ E₂
    (J₁ v) (J₂ w) a (D₁ v) (D₂ w) valid₁ contracts₁ valid₂ contracts₂ p₁ p₂ ?_ ?_ hgeom hp
  · have h := originalModel_closedCusp_metabelianDecomposition_eq_normalizer
        k κ c₁ i₁ M₁ eC₁ heC₁ j₁ hproj₁ hbase₁ Ω₁ hthree₁ ell (zx₁ v) v
        (M₁.pointEquivPlace.apply_symm_apply v.val) Q₁ hQ₁ hconst₁ hactual₁ halign₁
    with_reducible exact h
  · have h := originalModel_closedCusp_metabelianDecomposition_eq_normalizer
        k κ c₂ i₂ M₂ eC₂ heC₂ j₂ hproj₂ hbase₂ Ω₂ hthree₂ ell (zx₂ w) w
        (M₂.pointEquivPlace.apply_symm_apply w.val) Q₂ hQ₂ hconst₂ hactual₂ halign₂
    with_reducible exact h

/-- The original-model geometric subgroup match implies the full original
peripheral correspondence on the same aligned charts. -/
theorem originalModel_markedPeripheralOutput_of_input
    (hthree₁ : 3 ≤ Nat.card (M₁.openBoundaryPlaces j₁))
    (hthree₂ : 3 ≤ Nat.card (M₂.openBoundaryPlaces j₂))
    (ell : ℕ) [Fact ell.Prime] :
    ∀ Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂ Φ hΦ,
      OriginalModelMarkedPeripheralInput
        k κ c₁ i₁ M₁ eC₁ heC₁ j₁ hproj₁ hbase₁ Ω₁
        c₂ i₂ M₂ eC₂ heC₂ j₂ hproj₂ hbase₂ Ω₂ ell
        Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂ Φ hΦ →
      OriginalModelMarkedPeripheralOutput
        k κ c₁ i₁ M₁ eC₁ heC₁ j₁ hproj₁ hbase₁ Ω₁
        c₂ i₂ M₂ eC₂ heC₂ j₂ hproj₂ hbase₂ Ω₂ ell
        Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂ Φ hΦ := by
  intro Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂ Φ hΦ hmatch
  have hgeom := originalModel_markedPeripheralGeometry_of_inertia
    k κ c₁ i₁ M₁ eC₁ heC₁ j₁ hproj₁ hbase₁ Ω₁
    c₂ i₂ M₂ eC₂ heC₂ j₂ hproj₂ hbase₂ Ω₂ hthree₁ hthree₂ ell
    Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂ Φ hΦ hmatch
  exact originalModel_markedPeripheral_of_geometry
    k κ c₁ i₁ M₁ eC₁ heC₁ j₁ hproj₁ hbase₁ Ω₁
    c₂ i₂ M₂ eC₂ heC₂ j₂ hproj₂ hbase₂ Ω₂ hthree₁ hthree₂ ell
    Q₁ hQ₁ Q₂ hQ₂ hconst₁ hactual₁ halign₁ hconst₂ hactual₂ halign₂ Φ hΦ hgeom

end AnabelianGeometry.WeightFiltration
