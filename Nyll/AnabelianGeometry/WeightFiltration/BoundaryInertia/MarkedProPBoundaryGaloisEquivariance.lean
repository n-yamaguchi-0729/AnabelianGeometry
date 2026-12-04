/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729)
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryRangeGaloisAction
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.GeometricProPBoundaryGaloisAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.MarkedProPAbelianGaloisEquivariance
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundaryRangeComparison

/-! # Equivariance of the boundary correspondence under a marked metabelian map

Once both original coefficient embeddings are aligned, equivariance of a
correspondence on actual primary inertia ranges is forced by the arithmetic
marking and the injectivity of the target boundary labels.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open SchemeTheory EtaleFundamentalGroups.Inertia ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.FiniteStepSolvableQuotients AnabelianGeometry.GeometricFundamentalGroup
open NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactBoundaryGaloisKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable
    (k K : Type) [Field k] [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra k K] [IsSepClosure k K]
variable
    {C₁ U₁ : Scheme} [CompactSpace U₁] [QuasiSeparatedSpace U₁]
    (c₁ : C₁ ⟶ Spec (.of k)) (i₁ : U₁ ⟶ C₁)

variable
    [IsIntegral (Limits.pullback (specMap k K) (i₁ ≫ c₁))] [CompactSpace ↑(Limits.pullback (specMap
      k K) (i₁ ≫ c₁))]
    [ConnectedSpace (Limits.pullback (specMap k K) (i₁ ≫ c₁) : Scheme)]
    {F₁ : Type} [Field F₁] [Algebra K F₁]
    (M₁ : CurveModel K F₁)
    (eC₁ : M₁.C ≅ pullback c₁ (specMap k K))
    (heC₁ : eC₁.hom ≫ pullback.snd c₁ (specMap k K) = M₁.toBase)
    (j₁ : (Limits.pullback (specMap k K) (i₁ ≫ c₁)) ⟶ M₁.C) [IsOpenImmersion j₁] (hj₁ : DenseRange
      j₁)
    (hproj₁ : j₁ ≫ eC₁.hom ≫ pullback.fst c₁ (specMap k K) = pullback.snd (specMap k K) (i₁ ≫ c₁)
      ≫ i₁)
    (hbase₁ : j₁ ≫ M₁.toBase = pullback.fst (specMap k K) (i₁ ≫ c₁))
    [Algebra F₁ (Limits.pullback (specMap k K) (i₁ ≫ c₁)).functionField]
    (hfield₁ : algebraMap F₁ (Limits.pullback (specMap k K) (i₁ ≫ c₁)).functionField =
      (j₁.functionFieldMap hj₁).comp M₁.ffEquiv.toRingHom)
    {Ω₁ : Type} [Field Ω₁] [Algebra (Limits.pullback (specMap k K) (i₁ ≫ c₁)).functionField Ω₁]
      [Algebra F₁ Ω₁]
    [IsScalarTower F₁ (Limits.pullback (specMap k K) (i₁ ≫ c₁)).functionField Ω₁]
    [IsSepClosed Ω₁] [IsSepClosure (Limits.pullback (specMap k K) (i₁ ≫ c₁)).functionField Ω₁]
      [IsSepClosure F₁ Ω₁]
    [∀ p : M₁.openBoundaryPlaces j₁, Algebra p.val.toValuationSubring Ω₁]
    [∀ p : M₁.openBoundaryPlaces j₁, IsScalarTower p.val.toValuationSubring F₁ Ω₁]
    [Algebra K Ω₁]
    [∀ p : M₁.openBoundaryPlaces j₁, IsScalarTower K p.val.toValuationSubring Ω₁]
    (Q₁ : ∀ p : M₁.openBoundaryPlaces j₁,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω₁))
    [∀ p, (Q₁ p).IsMaximal]

variable
    {C₂ U₂ : Scheme} [CompactSpace U₂] [QuasiSeparatedSpace U₂]
    (c₂ : C₂ ⟶ Spec (.of k)) (i₂ : U₂ ⟶ C₂)

variable
    [IsIntegral (Limits.pullback (specMap k K) (i₂ ≫ c₂))] [CompactSpace ↑(Limits.pullback (specMap
      k K) (i₂ ≫ c₂))]
    [ConnectedSpace (Limits.pullback (specMap k K) (i₂ ≫ c₂) : Scheme)]
    {F₂ : Type} [Field F₂] [Algebra K F₂]
    (M₂ : CurveModel K F₂)
    (eC₂ : M₂.C ≅ pullback c₂ (specMap k K))
    (heC₂ : eC₂.hom ≫ pullback.snd c₂ (specMap k K) = M₂.toBase)
    (j₂ : (Limits.pullback (specMap k K) (i₂ ≫ c₂)) ⟶ M₂.C) [IsOpenImmersion j₂] (hj₂ : DenseRange
      j₂)
    (hproj₂ : j₂ ≫ eC₂.hom ≫ pullback.fst c₂ (specMap k K) = pullback.snd (specMap k K) (i₂ ≫ c₂)
      ≫ i₂)
    (hbase₂ : j₂ ≫ M₂.toBase = pullback.fst (specMap k K) (i₂ ≫ c₂))
    [Algebra F₂ (Limits.pullback (specMap k K) (i₂ ≫ c₂)).functionField]
    (hfield₂ : algebraMap F₂ (Limits.pullback (specMap k K) (i₂ ≫ c₂)).functionField =
      (j₂.functionFieldMap hj₂).comp M₂.ffEquiv.toRingHom)
    {Ω₂ : Type} [Field Ω₂] [Algebra (Limits.pullback (specMap k K) (i₂ ≫ c₂)).functionField Ω₂]
      [Algebra F₂ Ω₂]
    [IsScalarTower F₂ (Limits.pullback (specMap k K) (i₂ ≫ c₂)).functionField Ω₂]
    [IsSepClosed Ω₂] [IsSepClosure (Limits.pullback (specMap k K) (i₂ ≫ c₂)).functionField Ω₂]
      [IsSepClosure F₂ Ω₂]
    [∀ p : M₂.openBoundaryPlaces j₂, Algebra p.val.toValuationSubring Ω₂]
    [∀ p : M₂.openBoundaryPlaces j₂, IsScalarTower p.val.toValuationSubring F₂ Ω₂]
    [Algebra K Ω₂]
    [∀ p : M₂.openBoundaryPlaces j₂, IsScalarTower K p.val.toValuationSubring Ω₂]
    (Q₂ : ∀ p : M₂.openBoundaryPlaces j₂,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω₂))
    [∀ p, (Q₂ p).IsMaximal]

variable [IsCurveOver K F₂]

variable [Algebra k Ω₁] [IsScalarTower k K Ω₁]
    [Algebra k Ω₂] [IsScalarTower k K Ω₂]

include eC₁ heC₁ hproj₁ hbase₁ hj₁ hfield₁ eC₂ heC₂ hproj₂ hbase₂ hj₂ hfield₂ in
/-- For the original marked metabelian isomorphism, a matching of primary
boundary inertia in aligned geometric models implies literal Galois equivariance. -/
theorem markedProP_boundary_correspondence_galois_equivariance_of_alignedComparison
    (hcoef₁ : ((Limits.pullback (specMap k K) (i₁ ≫ c₁)).genericExtensionMorphism Ω₁) ≫
      pullback.fst (specMap k K) (i₁ ≫ c₁) =
      ξ K Ω₁)
    (hactualBase₁ : (((Limits.pullback (specMap k K) (i₁ ≫ c₁)).genericExtensionMorphism Ω₁) ≫
      pullback.snd (specMap k K) (i₁ ≫ c₁)) ≫
      (i₁ ≫ c₁) = ξ k Ω₁)
    (halign₁ : fieldFiberExtensionIso k K Ω₁ ≪≫
      (eqToIso (congrArg fiber hactualBase₁)).symm =
      ((nonempty_fiber_iso
        ((((Limits.pullback (specMap k K) (i₁ ≫ c₁)).genericExtensionMorphism Ω₁) ≫ pullback.snd
          (specMap k K) (i₁ ≫ c₁)) ≫ (i₁ ≫ c₁))
        (ξ k K)).some).symm)
    (hcoef₂ : ((Limits.pullback (specMap k K) (i₂ ≫ c₂)).genericExtensionMorphism Ω₂) ≫
      pullback.fst (specMap k K) (i₂ ≫ c₂) =
      ξ K Ω₂)
    (hactualBase₂ : (((Limits.pullback (specMap k K) (i₂ ≫ c₂)).genericExtensionMorphism Ω₂) ≫
      pullback.snd (specMap k K) (i₂ ≫ c₂)) ≫
      (i₂ ≫ c₂) = ξ k Ω₂)
    (halign₂ : fieldFiberExtensionIso k K Ω₂ ≪≫
      (eqToIso (congrArg fiber hactualBase₂)).symm =
      ((nonempty_fiber_iso
        ((((Limits.pullback (specMap k K) (i₂ ≫ c₂)).genericExtensionMorphism Ω₂) ≫ pullback.snd
          (specMap k K) (i₂ ≫ c₂)) ≫ (i₂ ≫ c₂))
        (ξ k K)).some).symm)
    (hthree₂ : 3 ≤ Nat.card (M₂.openBoundaryPlaces j₂))
    (ell : ℕ) [Fact ell.Prime] :
    let xi₁ := (pullback (specMap k K) (i₁ ≫ c₁)).genericExtensionMorphism Ω₁
    let xi₂ := (pullback (specMap k K) (i₂ ≫ c₂)).genericExtensionMorphism Ω₂
    let q₁ := arithmeticFundamentalGroupHom k K (i₁ ≫ c₁)
      (xi₁ ≫ pullback.snd (specMap k K) (i₁ ≫ c₁))
    let q₂ := arithmeticFundamentalGroupHom k K (i₂ ≫ c₂)
      (xi₂ ≫ pullback.snd (specMap k K) (i₂ ≫ c₂))
    let r₁ := arithmeticProPMetabelianProjection ell q₁
    let r₂ := arithmeticProPMetabelianProjection ell q₂
    ∀ (Φ : ArithmeticProPMetabelianQuotient ell q₁ ≃ₜ* ArithmeticProPMetabelianQuotient ell q₂)
      (hΦ : ∀ γ, r₂ (Φ γ) = r₁ γ),
    let E₁ := geometricProPMetabelianKernelEquiv k K U₁ (i₁ ≫ c₁) xi₁ ell
    let E₂ := geometricProPMetabelianKernelEquiv k K U₂ (i₂ ≫ c₂) xi₂ ell
    let eΔ := (E₁.trans
      (kernelContinuousMulEquiv Φ r₁.toMonoidHom r₂.toMonoidHom hΦ)).trans E₂.symm
    let α := metabelianInducedAbelianEquiv eΔ
    let π₁ := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) (Aut (fiber xi₁)))
    let π₂ := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) (Aut (fiber xi₂)))
    let B₁ := fun v : M₁.openBoundaryPlaces j₁ =>
      (genericPlaceInertia (pullback (specMap k K) (i₁ ≫ c₁)) v.val (Q₁ v)).map
        ((TopologicalAbelianization.mkₜ _).comp π₁).toMonoidHom
    let B₂ := fun v : M₂.openBoundaryPlaces j₂ =>
      (genericPlaceInertia (pullback (specMap k K) (i₂ ≫ c₂)) v.val (Q₂ v)).map
        ((TopologicalAbelianization.mkₜ _).comp π₂).toMonoidHom
    ∀ (τ : M₁.openBoundaryPlaces j₁ ≃ M₂.openBoundaryPlaces j₂)
      (_hτ : ∀ v, (B₁ v).map α.toMonoidHom = B₂ (τ v)),
    ∀ σ : K ≃ₐ[k] K,
      ∃ (θ₁ : M₁.C ≅ M₁.C) (θ₂ : M₂.C ≅ M₂.C)
        (g₁ : SemilinearAut K F₁) (g₂ : SemilinearAut K F₂),
        (θ₁.hom ≫ eC₁.hom ≫ pullback.fst c₁ (specMap k K) =
            eC₁.hom ≫ pullback.fst c₁ (specMap k K) ∧
          θ₁.hom ≫ M₁.toBase = M₁.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
          SemilinearAut.baseAut g₁ = σ.toRingEquiv ∧
          ∀ z w : SchemeHomOver (𝟙 (Spec (.of K))) M₁.toBase,
            w.1 ≫ θ₁.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z.1 →
              M₁.pointEquivPlace w = g₁ • M₁.pointEquivPlace z) ∧
        (θ₂.hom ≫ eC₂.hom ≫ pullback.fst c₂ (specMap k K) =
            eC₂.hom ≫ pullback.fst c₂ (specMap k K) ∧
          θ₂.hom ≫ M₂.toBase = M₂.toBase ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) ∧
          SemilinearAut.baseAut g₂ = σ.toRingEquiv ∧
          ∀ z w : SchemeHomOver (𝟙 (Spec (.of K))) M₂.toBase,
            w.1 ≫ θ₂.hom = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ z.1 →
              M₂.pointEquivPlace w = g₂ • M₂.pointEquivPlace z) ∧
        ∃ (hS₁ : ∀ p : Place K F₁,
              p ∈ M₁.openBoundaryPlaces j₁ ↔ g₁ • p ∈ M₁.openBoundaryPlaces j₁)
          (hS₂ : ∀ p : Place K F₂,
              p ∈ M₂.openBoundaryPlaces j₂ ↔ g₂ • p ∈ M₂.openBoundaryPlaces j₂),
          ∀ p : M₁.openBoundaryPlaces j₁,
            τ ⟨g₁ • p.val, (hS₁ p.val).mp p.property⟩ =
              ⟨g₂ • (τ p).val, (hS₂ (τ p).val).mp (τ p).property⟩ := by
  intro xi₁ xi₂ q₁ q₂ r₁ r₂ Φ hΦ E₁ E₂ eΔ α π₁ π₂ B₁ B₂ τ hτ σ
  obtain ⟨θ₁, g₁, hθ₁proj, hθ₁base, hg₁, hpoint₁, hS₁, hr₁⟩ :=
    boundary_geometric_proP_range_action_of_alignedComparison
      k K c₁ i₁ M₁ eC₁ heC₁ j₁ hj₁ hproj₁ hbase₁ hfield₁ Q₁ ell
      hcoef₁ hactualBase₁ halign₁ σ
  obtain ⟨θ₂, g₂, hθ₂proj, hθ₂base, hg₂, hpoint₂, hS₂, hr₂⟩ :=
    boundary_geometric_proP_range_action_of_alignedComparison
      k K c₂ i₂ M₂ eC₂ heC₂ j₂ hj₂ hproj₂ hbase₂ hfield₂ Q₂ ell
      hcoef₂ hactualBase₂ halign₂ σ
  refine ⟨θ₁, θ₂, g₁, g₂, ⟨hθ₁proj, hθ₁base, hg₁, hpoint₁⟩,
    ⟨hθ₂proj, hθ₂base, hg₂, hpoint₂⟩, hS₁, hS₂, ?_⟩
  have hπ₂ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π₂.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  have hB₂ : Function.Injective B₂ :=
    genericPlaceInertia_proPAbelian_range_injective M₂ j₂ hj₂ hfield₂ Q₂ ell π₂ hπ₂ hthree₂
  have hα := markedProPMetabelianInducedAbelianEquiv_galois
    k K U₁ U₂ (i₁ ≫ c₁) (i₂ ≫ c₂) xi₁ xi₂ ell σ Φ hΦ
  intro v
  exact boundaryRange_correspondence_equivariant B₁ B₂ hB₂
    α.toMulEquiv τ hτ (geometricProPAbelianGaloisAction k K U₁ (i₁ ≫ c₁) xi₁ ell σ)
    (geometricProPAbelianGaloisAction k K U₂ (i₂ ≫ c₂) xi₂ ell σ)
    (fun w => ⟨g₁ • w.val, (hS₁ w.val).mp w.property⟩)
    (fun w => ⟨g₂ • w.val, (hS₂ w.val).mp w.property⟩) hr₁ hr₂ hα v

end AnabelianGeometry.WeightFiltration
