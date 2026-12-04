/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MetabelianCuspLiftRecognition
public import Nyll.AnabelianGeometry.CuspidalInertia.CuspOrbitNaturality

/-! # The cusp correspondence of the original arithmetic metabelian isomorphism -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve SchemeTheory NeronModelInfra
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Completion
open ProCGroups.FiniteGeneration ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.CuspidalInertia AnabelianGeometry.GeometricFundamentalGroup
open scoped commutatorElement

namespace AnabelianGeometry.WeightFiltration

attribute [local instance]
  placeBaseAmbientAlgebra placeBaseAmbientTower placeConstantAmbientTower
  proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

variable
    (k κ : Type) [Field k] [CharZero k] [Field.FG k]
    [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ] [IsSepClosure k κ]
    {C₁ X₁ : Scheme} [IsIntegral C₁] [IsIntegral X₁]
    [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    (c₁ : C₁ ⟶ Spec (.of k)) [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
    [GeometricallyIntegral c₁]
    (i₁ : X₁ ⟶ C₁) [IsOpenImmersion i₁]
    [IsIntegral (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme)]
    [IsNormalIntegral (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme)]
    [IsLocallyNoetherian (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme)]
    [ConnectedSpace (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme)]
    [CompactSpace (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme)]
    [Algebra κ (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme).functionField]
    [IsCurveOver κ (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme).functionField]
    [Algebra.EssFiniteType κ (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme).functionField]
    {Ω₁ : Type} [Field Ω₁] [IsSepClosed Ω₁] [IsAlgClosed Ω₁]
    [Algebra (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme).functionField Ω₁]
    [IsSepClosure (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme).functionField Ω₁]
    [Algebra κ Ω₁] [Algebra k Ω₁] [IsScalarTower k κ Ω₁]
    [IsScalarTower κ (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme).functionField Ω₁]
    (M₁ : CurveModel κ (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme).functionField)
    (Miso₁ : M₁.C ≅ pullback c₁ (specMap k κ))
    (hMiso₁ : Miso₁.hom ≫ pullback.snd c₁ (specMap k κ) = M₁.toBase)
    (j₁ : (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme) ⟶ M₁.C) [IsOpenImmersion j₁]
    [QuasiCompact j₁] [QuasiSeparated j₁] (hj₁ : DenseRange j₁)
    (hfield₁ : algebraMap (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme).functionField
      (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme).functionField =
       (j₁.functionFieldMap hj₁).comp M₁.ffEquiv.toRingHom)
    (hproj₁ : j₁ ≫ Miso₁.hom ≫ pullback.fst c₁ (specMap k κ) =
      pullback.snd (specMap k κ) (i₁ ≫ c₁) ≫ i₁)
    (hbase₁ : j₁ ≫ M₁.toBase = pullback.fst (specMap k κ) (i₁ ≫ c₁))
    (Q₁ : ∀ s : M₁.openBoundaryPlaces j₁,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω₁))
    [∀ s, (Q₁ s).IsMaximal]

variable
    {C₂ X₂ : Scheme} [IsIntegral C₂] [IsIntegral X₂]
    [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (c₂ : C₂ ⟶ Spec (.of k)) [IsProper c₂] [SmoothOfRelativeDimension 1 c₂]
    [GeometricallyIntegral c₂]
    (i₂ : X₂ ⟶ C₂) [IsOpenImmersion i₂]
    [IsIntegral (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme)]
    [IsNormalIntegral (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme)]
    [IsLocallyNoetherian (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme)]
    [ConnectedSpace (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme)]
    [CompactSpace (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme)]
    [Algebra κ (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme).functionField]
    [IsCurveOver κ (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme).functionField]
    [Algebra.EssFiniteType κ (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme).functionField]
    {Ω₂ : Type} [Field Ω₂] [IsSepClosed Ω₂] [IsAlgClosed Ω₂]
    [Algebra (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme).functionField Ω₂]
    [IsSepClosure (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme).functionField Ω₂]
    [Algebra κ Ω₂] [Algebra k Ω₂] [IsScalarTower k κ Ω₂]
    [IsScalarTower κ (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme).functionField Ω₂]
    (M₂ : CurveModel κ (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme).functionField)
    (Miso₂ : M₂.C ≅ pullback c₂ (specMap k κ))
    (hMiso₂ : Miso₂.hom ≫ pullback.snd c₂ (specMap k κ) = M₂.toBase)
    (j₂ : (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme) ⟶ M₂.C) [IsOpenImmersion j₂]
    [QuasiCompact j₂] [QuasiSeparated j₂] (hj₂ : DenseRange j₂)
    (hfield₂ : algebraMap (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme).functionField
      (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme).functionField =
       (j₂.functionFieldMap hj₂).comp M₂.ffEquiv.toRingHom)
    (hproj₂ : j₂ ≫ Miso₂.hom ≫ pullback.fst c₂ (specMap k κ) =
      pullback.snd (specMap k κ) (i₂ ≫ c₂) ≫ i₂)
    (hbase₂ : j₂ ≫ M₂.toBase = pullback.fst (specMap k κ) (i₂ ≫ c₂))
    (Q₂ : ∀ s : M₂.openBoundaryPlaces j₂,
      Ideal (normalizationCommAlgCat s.val.toValuationSubring Ω₂))
    [∀ s, (Q₂ s).IsMaximal]

variable (p : ℕ) [Fact p.Prime]

local notation "Y₁" => (pullback (specMap k κ) (i₁ ≫ c₁) : Scheme)
local notation "ξY₁" => Scheme.genericExtensionMorphism Y₁ Ω₁
local notation "u₁" => pullback.snd (specMap k κ) (i₁ ≫ c₁)
local notation "Δ₁" => π₁ᵉᵗ(ξY₁)
local notation "P₁" => Δ₁ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) Δ₁
local notation "Gₘ₁" => MaxSolvQuot P₁ 2
local notation "q₁" => arithmeticFundamentalGroupHom k κ (i₁ ≫ c₁) (ξY₁ ≫ u₁)
local notation "r₁" => arithmeticProPMetabelianProjection p q₁
local notation "e₁" => geometricProPMetabelianKernelEquiv k κ X₁ (i₁ ≫ c₁) ξY₁ p
local notation "π₁" => (ContinuousMonoidHom.quotientMk
  (proCResidualCore (FiniteGroupClass.pGroup p) Δ₁))
local notation "D₁" => retainedCuspInertia k κ c₁ i₁ M₁ j₁ hj₁ hfield₁ Q₁ π₁
local instance criterionGeometricTDS₁ : TotallyDisconnectedSpace Gₘ₁ :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P₁ 2) (topDerivedTop_isClosedInst (G := P₁) (m := 2))

local instance criterionKernelTDS₁ : TotallyDisconnectedSpace (r₁).toMonoidHom.ker :=
  (e₁).toHomeomorph.totallyDisconnectedSpace

local instance criterionKernelCompact₁ : CompactSpace (r₁).toMonoidHom.ker :=
  (e₁).toHomeomorph.compactSpace

local notation "hG₁" => proPMetabelian_hasPGroupOpenNormalBasis p Δ₁
local notation "hP₁" => HasOpenNormalBasisInClass.of_surjective
  (FiniteGroupClass.pGroup_formation p) hG₁ (ContinuousMonoidHom.toContinuousMonoidHom e₁)
    (ContinuousMulEquiv.surjective e₁)

local notation "I₁" => criterionCuspKernel k κ c₁ i₁ M₁ j₁ hj₁ hfield₁ Q₁ p

local notation "Y₂" => (pullback (specMap k κ) (i₂ ≫ c₂) : Scheme)
local notation "ξY₂" => Scheme.genericExtensionMorphism Y₂ Ω₂
local notation "u₂" => pullback.snd (specMap k κ) (i₂ ≫ c₂)
local notation "Δ₂" => π₁ᵉᵗ(ξY₂)
local notation "P₂" => Δ₂ ⧸ proCResidualCore (FiniteGroupClass.pGroup p) Δ₂
local notation "Gₘ₂" => MaxSolvQuot P₂ 2
local notation "q₂" => arithmeticFundamentalGroupHom k κ (i₂ ≫ c₂) (ξY₂ ≫ u₂)
local notation "r₂" => arithmeticProPMetabelianProjection p q₂
local notation "e₂" => geometricProPMetabelianKernelEquiv k κ X₂ (i₂ ≫ c₂) ξY₂ p
local notation "π₂" => (ContinuousMonoidHom.quotientMk
  (proCResidualCore (FiniteGroupClass.pGroup p) Δ₂))
local notation "D₂" => retainedCuspInertia k κ c₂ i₂ M₂ j₂ hj₂ hfield₂ Q₂ π₂
local instance criterionGeometricTDS₂ : TotallyDisconnectedSpace Gₘ₂ :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (topDerivedTop P₂ 2) (topDerivedTop_isClosedInst (G := P₂) (m := 2))

local instance criterionKernelTDS₂ : TotallyDisconnectedSpace (r₂).toMonoidHom.ker :=
  (e₂).toHomeomorph.totallyDisconnectedSpace

local instance criterionKernelCompact₂ : CompactSpace (r₂).toMonoidHom.ker :=
  (e₂).toHomeomorph.compactSpace

local notation "hG₂" => proPMetabelian_hasPGroupOpenNormalBasis p Δ₂
local notation "hP₂" => HasOpenNormalBasisInClass.of_surjective
  (FiniteGroupClass.pGroup_formation p) hG₂ (ContinuousMonoidHom.toContinuousMonoidHom e₂)
    (ContinuousMulEquiv.surjective e₂)

local notation "I₂" => criterionCuspKernel k κ c₂ i₂ M₂ j₂ hj₂ hfield₂ Q₂ p

include hj₁ hfield₁ hproj₁ hbase₁ hMiso₁ hj₂ hfield₂ hproj₂ hbase₂ hMiso₂ in
/-- The arithmetic isomorphism determines a unique correspondence of the
geometric cusp labels by the conjugacy classes of their original inertia. -/
theorem metabelian_marked_existsUnique_cuspCorrespondence
    (hthree₁ : 3 ≤ Nat.card (M₁.openBoundaryPlaces j₁))
    (hthree₂ : 3 ≤ Nat.card (M₂.openBoundaryPlaces j₂))
    (hconst₁ : ξY₁ ≫ pullback.fst (specMap k κ) (i₁ ≫ c₁) = ξ κ Ω₁)
    (hconst₂ : ξY₂ ≫ pullback.fst (specMap k κ) (i₂ ≫ c₂) = ξ κ Ω₂)
    (hactual₁ : (ξY₁ ≫ u₁) ≫ (i₁ ≫ c₁) = ξ k Ω₁)
    (hactual₂ : (ξY₂ ≫ u₂) ≫ (i₂ ≫ c₂) = ξ k Ω₂)
    (halign₁ : fieldFiberExtensionIso k κ Ω₁ ≪≫ (eqToIso (congrArg fiber hactual₁)).symm =
      ((nonempty_fiber_iso ((ξY₁ ≫ u₁) ≫ (i₁ ≫ c₁)) (ξ k κ)).some).symm)
    (halign₂ : fieldFiberExtensionIso k κ Ω₂ ≪≫ (eqToIso (congrArg fiber hactual₂)).symm =
      ((nonempty_fiber_iso ((ξY₂ ≫ u₂) ≫ (i₂ ≫ c₂)) (ξ k κ)).some).symm)
    (φ : ArithmeticProPMetabelianQuotient p q₁ ≃ₜ* ArithmeticProPMetabelianQuotient p q₂)
    (hφ : ∀ γ, r₂ (φ γ) = r₁ γ) :
    let ψ := kernelContinuousMulEquiv φ (r₁).toMonoidHom (r₂).toMonoidHom hφ
    ∃! τ : M₁.openBoundaryPlaces j₁ ≃ M₂.openBoundaryPlaces j₂,
      ∀ s : M₁.openBoundaryPlaces j₁, ∃ a : (r₂).toMonoidHom.ker,
        (I₁ s).toSubgroup.map ψ.toMonoidHom =
          (I₂ (τ s)).toSubgroup.map (MulAut.conj a).toMonoidHom := by
  exact existsUnique_recognized_cuspLabelEquiv p r₁ hP₁ r₂ hP₂ I₁ I₂
    (fun s => ⟨criterion_cuspKernel_exists_generator k κ c₁ i₁ M₁ j₁ hj₁ hfield₁ Q₁ p hthree₁ s,
      criterion_cusp_conditions k κ c₁ i₁ M₁ Miso₁ hMiso₁
        j₁ hj₁ hfield₁ hproj₁ hbase₁ Q₁ p hthree₁ hconst₁ hactual₁ halign₁ s⟩)
    (fun s => ⟨criterion_cuspKernel_exists_generator k κ c₂ i₂ M₂ j₂ hj₂ hfield₂ Q₂ p hthree₂ s,
      criterion_cusp_conditions k κ c₂ i₂ M₂ Miso₂ hMiso₂
        j₂ hj₂ hfield₂ hproj₂ hbase₂ Q₂ p hthree₂ hconst₂ hactual₂ halign₂ s⟩)
    (fun J hg hc ht =>
      (metabelian_cuspKernel_iff_cyclotomic_and_normallyTerminal k κ c₁ i₁ M₁ Miso₁ hMiso₁
        j₁ hj₁ hfield₁ hproj₁ hbase₁ Q₁ p hthree₁ hconst₁ hactual₁ halign₁ J hg).mpr ⟨hc, ht⟩)
    (fun J hg hc ht =>
      (metabelian_cuspKernel_iff_cyclotomic_and_normallyTerminal k κ c₂ i₂ M₂ Miso₂ hMiso₂
        j₂ hj₂ hfield₂ hproj₂ hbase₂ Q₂ p hthree₂ hconst₂ hactual₂ halign₂ J hg).mpr ⟨hc, ht⟩)
    (criterion_cuspKernel_abelianization_injective k κ c₁ i₁ M₁ j₁ hj₁ hfield₁ Q₁ p hthree₁)
    (criterion_cuspKernel_abelianization_injective k κ c₂ i₂ M₂ j₂ hj₂ hfield₂ Q₂ p hthree₂) φ hφ

end AnabelianGeometry.WeightFiltration
