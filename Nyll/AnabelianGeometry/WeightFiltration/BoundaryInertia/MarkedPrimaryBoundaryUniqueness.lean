/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.ProC.MaximalQuotients.ArithmeticProPQuotient
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.CurveArithmeticMetabelianKernel
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedMetabelianCuspData
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedPrimaryInertiaRecognition
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.PrimaryBoundaryRangeComparison

/-!
# Uniqueness of the recognized boundary place

For each rational source cusp, the given marked arithmetic isomorphism
determines exactly one original target boundary place through its image in
the pro-p abelianization.
-/

public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory.PreGaloisCategory SchemeTheory EtaleFundamentalGroups.Inertia
open EtaleFundamentalGroups AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.FreeProC ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration

attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower
  placeConstantAmbientTower proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace
  compactMarkedCuspKernel markedCuspSourceSMulRatFunc markedCuspSourceCurve

open scoped RatFunc
attribute [local instance] Polynomial.algebra

variable
    (k κ : Type) [Field k] [CharZero k] [Field.FG k] [Field κ] [CharZero κ] [IsAlgClosed κ]
    [Algebra k κ] [IsSepClosure k κ] [IsAlgClosure k κ]
    {C X₁ : Scheme} [IsIntegral C] [IsIntegral X₁]
    [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    (c : C ⟶ Spec (.of k)) (i : X₁ ⟶ C)

variable
    [IsIntegral (Limits.pullback (specMap k κ) (i ≫ c))]
    [CompactSpace ↥(Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
    [ConnectedSpace ↥(Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
    (M : CurveModel κ (RatFunc κ))
    (eC : M.C ≅ Limits.pullback c (specMap k κ))
    (heC : eC.hom ≫ Limits.pullback.snd c (specMap k κ) = M.toBase)
    (j : (Limits.pullback (specMap k κ) (i ≫ c)) ⟶ M.C) [IsOpenImmersion j] (hj : DenseRange j)
    (hproj : j ≫ eC.hom ≫ Limits.pullback.fst c (specMap k κ) = (Limits.pullback.snd (specMap k κ)
      (i ≫ c)) ≫ i)
    (hbase : j ≫ M.toBase = Limits.pullback.fst (specMap k κ) (i ≫ c))
    [Algebra (RatFunc κ) (Limits.pullback (specMap k κ) (i ≫ c)).functionField]
    (hfield : algebraMap (RatFunc κ) (Limits.pullback (specMap k κ) (i ≫ c)).functionField =
      (j.denseFieldMap hj).comp M.ffEquiv.toRingHom)
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    [Algebra (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω] [Algebra (RatFunc κ) Ω]
    [IsScalarTower (RatFunc κ) (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsSepClosure (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω]
    [IsSepClosure (RatFunc κ) Ω]
    [∀ p : M.openBoundaryPlaces j, Algebra p.val.toValuationSubring Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower p.val.toValuationSubring (RatFunc κ) Ω]
    [Algebra κ Ω]
    [∀ p : M.openBoundaryPlaces j, IsScalarTower κ p.val.toValuationSubring Ω]
    (Q : ∀ p : M.openBoundaryPlaces j,
      Ideal (normalizationCommAlgCat p.val.toValuationSubring Ω))
    [∀ p, (Q p).IsMaximal]
    [Finite (M.openBoundaryPlaces j)] [Nontrivial (M.openBoundaryPlaces j)]

variable
    [Algebra (RatFunc k) Ω] [IsScalarTower (RatFunc k) (RatFunc κ) Ω]
    [Algebra k Ω] [IsScalarTower k κ Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsScalarTower κ (RatFunc κ) Ω]
    [IsGalois (RatFunc k) Ω] [Algebra.IsAlgebraic (RatFunc κ) Ω]
    [IsSepClosure (RatFunc k) Ω]
    (V : Place k (RatFunc k)) (hV : V.IsRational)
    [Algebra V.toValuationSubring Ω]
    [IsScalarTower V.toValuationSubring (RatFunc k) Ω]

variable
    [IsNormalIntegral (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
    [IsLocallyNoetherian (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)]
    [QuasiCompact j] [QuasiSeparated j]
    [Algebra κ (Limits.pullback (specMap k κ) (i ≫ c)).functionField]
    [IsScalarTower κ (RatFunc κ) (Limits.pullback (specMap k κ) (i ≫ c)).functionField]
    [IsScalarTower κ (Limits.pullback (specMap k κ) (i ≫ c)).functionField Ω]

variable
    {C₂ X₂ : Scheme} [IsIntegral X₂] [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
    (jX₂ : X₂ ⟶ C₂) [IsOpenImmersion jX₂]
    [IsIntegral (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme)]
    [IsNormalIntegral (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme)]
    [IsLocallyNoetherian (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme)]
    [ConnectedSpace (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme)]
    [CompactSpace (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme)]
    [Algebra κ (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme).functionField]
    [IsCurveOver κ (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme).functionField]
    {Ω₂ : Type} [Field Ω₂] [IsSepClosed Ω₂]
    [Algebra (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme).functionField Ω₂]
    [IsSepClosure (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme).functionField Ω₂]
    [Algebra κ Ω₂]
    [IsScalarTower κ (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme).functionField Ω₂]
    (M₂ : CurveModel κ (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme).functionField)
    (j₂ : (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme) ⟶ M₂.C)
    [IsOpenImmersion j₂] [QuasiCompact j₂] [QuasiSeparated j₂]
    (hj₂ : DenseRange j₂)
    (hfield₂ : algebraMap
      (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme).functionField
      (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme).functionField =
        (j₂.denseFieldMap hj₂).comp M₂.ffEquiv.toRingHom)
    (hbase₂ : j₂ ≫ M₂.toBase = Limits.pullback.fst (specMap k κ) (jX₂ ≫ c₂))
    (Q₂ : ∀ q : M₂.openBoundaryPlaces j₂,
      Ideal (normalizationCommAlgCat q.val.toValuationSubring Ω₂))
    [∀ q, (Q₂ q).IsMaximal]

include eC heC hproj hbase hV hj hfield hj₂ hfield₂ hbase₂ in
/-- The recognized target cusp for each rational source cusp is unique. -/
theorem actual_marked_primary_inertia_image_recognition_unique
    (hπ : DenseRange (eC.hom ≫ Limits.pullback.fst c (specMap k κ)))
    (e0 : RatFunc k ≃+* C.functionField)
    (hchart : ∀ x : RatFunc k,
      (eC.hom ≫ Limits.pullback.fst c (specMap k κ)).denseFieldMap hπ (e0 x) =
        M.ffEquiv (algebraMap (RatFunc k) (RatFunc κ) x))
    (p : M.openBoundaryPlaces j)
    (hord : ∀ x : RatFunc k,
      p.val.ord (algebraMap (RatFunc k) (RatFunc κ) x) = V.ord x)
    (jgeom : Spec (.of (RatFunc κ)) ⟶ (Limits.pullback (specMap k κ) (i ≫ c)))
    (jarith : Spec (.of (RatFunc k)) ⟶ X₁)
    (hchartpoint : ((Limits.pullback (specMap k κ) (i ≫ c)).genericExtensionMorphism Ω) ≫ 𝟙
      (Limits.pullback (specMap k κ) (i ≫ c)) =
      Spec.map (CommRingCat.ofHom (algebraMap (RatFunc κ) Ω)) ≫ jgeom)
    (hpoint : (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc κ) Ω)) ≫ jgeom) ≫
      (Limits.pullback.snd (specMap k κ) (i ≫ c)) =
      Spec.map (CommRingCat.ofHom (algebraMap (RatFunc k) Ω)) ≫ jarith)
    (hbasearith : (Spec.map (CommRingCat.ofHom (algebraMap (RatFunc k) Ω)) ≫ jarith) ≫
      (i ≫ c) = Spec.map (CommRingCat.ofHom (algebraMap k Ω)))
    (hthree₁ : 3 ≤ Nat.card (M.openBoundaryPlaces j))
    (hthree₂ : 3 ≤ Nat.card (M₂.openBoundaryPlaces j₂))
    (ell : ℕ) [Fact ell.Prime] :
    let xi₁ := ((Limits.pullback (specMap k κ) (i ≫ c) : Scheme)).genericExtensionMorphism Ω
    let xi₂ := Scheme.genericExtensionMorphism
      (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme) Ω₂
    let q₁ := arithmeticFundamentalGroupHom k κ (i ≫ c)
      (xi₁ ≫ Limits.pullback.snd (specMap k κ) (i ≫ c))
    let q₂ := arithmeticFundamentalGroupHom k κ (jX₂ ≫ c₂)
      (xi₂ ≫ Limits.pullback.snd (specMap k κ) (jX₂ ≫ c₂))
    ∀ (Φ : ArithmeticProPMetabelianQuotient ell q₁ ≃ₜ*
        ArithmeticProPMetabelianQuotient ell q₂)
      (hΦ : ∀ γ, arithmeticProPMetabelianProjection ell q₂ (Φ γ) =
        arithmeticProPMetabelianProjection ell q₁ γ),
    let E₁ := geometricProPMetabelianKernelEquiv k κ X₁ (i ≫ c) xi₁ ell
    let E₂ := geometricProPMetabelianKernelEquiv k κ X₂ (jX₂ ≫ c₂) xi₂ ell
    let eΔ := (E₁.trans (kernelContinuousMulEquiv Φ
      (arithmeticProPMetabelianProjection ell q₁).toMonoidHom
      (arithmeticProPMetabelianProjection ell q₂).toMonoidHom hΦ)).trans E₂.symm
    let α := metabelianInducedAbelianEquiv eΔ
    let π₁ := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) (Aut (fiber xi₁)))
    let π₂ := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) (Aut (fiber xi₂)))
    ∃! q : M₂.openBoundaryPlaces j₂,
      (((genericPlaceInertia (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)
          p.val (Q p)).map π₁.toMonoidHom).map
            (TopologicalAbelianization.mk _)).map α.toMonoidHom =
        (genericPlaceInertia (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme)
          q.val (Q₂ q)).map ((TopologicalAbelianization.mkₜ _).comp π₂).toMonoidHom := by
  intro xi₁ xi₂ q₁ q₂ Φ hΦ E₁ E₂ eΔ α π₁ π₂
  obtain ⟨q, hq⟩ := actual_marked_primary_inertia_image_recognition
    k κ c i M eC heC j hj hproj hbase hfield Q V hV c₂ jX₂ M₂ j₂ hj₂ hfield₂ hbase₂ Q₂
    hπ e0 hchart p hord jgeom jarith hchartpoint hpoint hbasearith hthree₁ hthree₂ ell Φ hΦ
  refine ⟨q, hq, ?_⟩
  intro q' hq'
  have hπ₂ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π₂.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  exact genericPlaceInertia_proPAbelian_range_injective M₂ j₂ hj₂ hfield₂ Q₂
    ell π₂ hπ₂ hthree₂ (hq'.symm.trans hq)

end AnabelianGeometry.WeightFiltration
