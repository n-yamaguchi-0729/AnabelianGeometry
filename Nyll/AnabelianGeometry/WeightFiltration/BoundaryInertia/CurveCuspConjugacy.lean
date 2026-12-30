module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveCuspCyclotomicAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.GenusZeroMetabelianCyclotomicAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurveInertiaFreeBasis
public import Nyll.AnabelianGeometry.KummerTheory.CyclotomicInfiniteOrderClosure
public import Nyll.ProCGroups.CrowellExactSequence.Applications.ActualFreeProPBasisRigidity
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualUniversalProperty

/-! # Actual genus-zero cusp conjugacy from the original arithmetic action

The original target cusp supplies a free-basis generator, an actual arithmetic
lift, and both cyclotomic-action hypotheses. The original finite-generation
hypothesis supplies the infinite-order scalar. Only the preceding abelian
identification and the conjugacy-of-power condition on the candidate remain
explicit; the abelian inertia correspondence itself is not claimed here.
-/

public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory.PreGaloisCategory SchemeTheory EtaleFundamentalGroups.Inertia
open EtaleFundamentalGroups AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients ProCGroups.Completion ProCGroups.FreeProC
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration
attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower
  placeConstantAmbientTower proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance actualConjugacyAbelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (TopologicalAbelianization G) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
    (Subgroup.closedCommutator G) (Subgroup.isClosed_closedCommutator G)

local instance actualConjugacyMetabelianTDS
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (MaxSolvQuot G 2) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _
    (topDerivedTop_isClosedInst (G := G) (m := 2))

local instance compactActualConjugacyKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

section SourceChart

open scoped RatFunc
attribute [local instance] Polynomial.algebra

local instance (priority := 2000) actualCurveConjugacySMulRatFunc
    {A E : Type*} [CommSemiring A] [Field E]
    [Algebra A (RatFunc E)] : SMul A (RatFunc E) :=
  (inferInstance : Algebra A (RatFunc E)).toSMul

variable
    (k κ : Type) [Field k] [CharZero k] [Field κ] [CharZero κ] [IsAlgClosed κ]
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

local instance actualCurveConjugacyCurve : IsCurveOver κ (RatFunc κ) :=
  AlgebraicCurve.instIsCurveOverRatFunc κ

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


include eC heC hproj hbase hV hj hfield in
/-- The original cusp constructs every rigidity input on the original geometric
metabelian group; the candidate's abelian class is retained explicitly. -/
theorem actual_genusZero_cusp_conjugacy_criterion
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
    (hrational : ∀ v : M.openBoundaryPlaces j, ∃ W : Place k (RatFunc k),
      W.IsRational ∧ ∀ a : RatFunc k,
        v.val.ord (algebraMap (RatFunc k) (RatFunc κ) a) = W.ord a)
    (hfg : Field.FG k) (ell : ℕ) [Fact ell.Prime] :
    let xi := ((Limits.pullback (specMap k κ) (i ≫ c) : Scheme)).genericExtensionMorphism Ω
    let G := Aut (fiber xi)
    let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
    let π : G →ₜ* P := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup ell) G)
    let hP : HasPGroupOpenNormalBasis ell P :=
      proCResidualCoreQuotient_hasOpenNormalBasisInClass (FiniteGroupClass.pGroup_formation ell)
    let hM := metabelian_hasPGroupOpenNormalBasis P ell hP
    let q := arithmeticFundamentalGroupHom k κ (i ≫ c)
      (xi ≫ Limits.pullback.snd (specMap k κ) (i ≫ c))
    ∃ x : P, (Subgroup.zpowers x).topologicalClosure =
        (genericPlaceInertia (Limits.pullback (specMap k κ) (i ≫ c)) p.val (Q p)).map
          π.toMonoidHom ∧
      ∃ σ : Gal(κ/k), ¬ IsOfFinOrder (cyclotomicCharacter κ ell σ.toRingEquiv) ∧
        ∃ γ : ArithmeticProPMetabelianQuotient ell q,
          arithmeticProPMetabelianProjection ell q γ = σ ∧
          ∀ z : MaxSolvQuot P 2,
            metabelianAbelianProjection P z =
              metabelianAbelianProjection P (toMaxSolvQuot P 2 x) →
            ((∃ h : MaxSolvQuot P 2,
              h * geometricProPMetabelianConjugation k κ X₁ (i ≫ c) xi ell γ z * h⁻¹ =
                padicPowerHom ell hM z (Multiplicative.ofAdd
                  (cyclotomicCharacter κ ell σ.toRingEquiv : ℤ_[ell]))) ↔
              ∃ d : MaxSolvQuot P 2, d * z * d⁻¹ = toMaxSolvQuot P 2 x) := by
  intro xi G P π hP hM q
  obtain ⟨σ, hσ⟩ := KummerTheory.exists_infiniteOrder_cyclotomic_in_closure_of_fg
    k κ hfg ell
  obtain ⟨γ, hlabel, haction⟩ := actual_rationalCusp_geometricMetabelian_cyclotomic
    k κ c i M eC heC j hj hproj hbase hfield Q V hV hπ e0 hchart p hord
      jgeom jarith hchartpoint hpoint hbasearith hthree₁ ell σ
  obtain ⟨w, hwp⟩ := exists_ne p
  have hπmax : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π.toMonoidHom :=
    isMaximalProCQuotient_residualCore
      (FiniteGroupClass.pGroup_formation ell) (FiniteGroupClass.pGroup_hereditary ell)
  obtain ⟨I, μ, hcard, hμ, b, hgen⟩ :=
    exists_freeProPBasis_generating_boundaryInertia M j hj hfield p w hwp.symm (Q p)
      ell P π hπmax
  let η := ContinuousMonoidHom.ofClass
    (geometricProPMetabelianConjugation k κ X₁ (i ≫ c) xi ell γ)
  have hscalar (z : MaxSolvQuot P 2) : metabelianAbelianProjection P (η z) =
      padicPowerHom ell
        (abelianization_hasPGroupOpenNormalBasis P ell hμ.hasOpenNormalBasisInClass)
        (metabelianAbelianProjection P z)
        (Multiplicative.ofAdd (cyclotomicCharacter κ ell σ.toRingEquiv : ℤ_[ell])) := by
    have hs := genusZero_geometricMetabelianConjugation_abelian_cyclotomic
      k κ c i M eC heC j hj hproj hbase hfield Q hπ e0 hchart hrational ell γ z
    have hs' : metabelianAbelianProjection P (η z) =
        padicPowerHom ell
          (abelianization_hasPGroupOpenNormalBasis P ell hμ.hasOpenNormalBasisInClass)
          (metabelianAbelianProjection P z) (Multiplicative.ofAdd
            (cyclotomicCharacter κ ell
              (arithmeticProPMetabelianProjection ell q γ).toRingEquiv : ℤ_[ell])) := hs
    exact hs'.trans (congrArg (fun s : Gal(κ/k) => padicPowerHom ell
      (abelianization_hasPGroupOpenNormalBasis P ell hμ.hasOpenNormalBasisInClass)
      (metabelianAbelianProjection P z)
      (Multiplicative.ofAdd (cyclotomicCharacter κ ell s.toRingEquiv : ℤ_[ell]))) hlabel)
  have hmem : μ b ∈
      (genericPlaceInertia (Limits.pullback (specMap k κ) (i ≫ c)) p.val (Q p)).map
        π.toMonoidHom := by
    exact hgen.le
      ((Subgroup.zpowers (μ b)).le_topologicalClosure (Subgroup.mem_zpowers (μ b)))
  obtain ⟨g, hg, hgμ⟩ := hmem
  obtain ⟨t, ht⟩ := (boundaryPlaceInertiaLift_range M j hj hfield Q p).ge hg
  have hμt : π (boundaryPlaceInertiaLift M j hj hfield Q p t) = μ b :=
    (congrArg π ht).trans hgμ
  have hx : η (toMaxSolvQuot P 2 (μ b)) =
      padicPowerHom ell
        (metabelian_hasPGroupOpenNormalBasis P ell hμ.hasOpenNormalBasisInClass)
        (toMaxSolvQuot P 2 (μ b))
        (Multiplicative.ofAdd (cyclotomicCharacter κ ell σ.toRingEquiv : ℤ_[ell])) := by
    rw [← hμt]
    exact haction t
  refine ⟨μ b, hgen, σ, hσ, γ, hlabel, ?_⟩
  intro z hab
  exact actualFreeProPBasis_tame_conjugacy_iff hμ hcard b η
    (cyclotomicCharacter κ ell σ.toRingEquiv) hσ hscalar hx z hab

end SourceChart
end AnabelianGeometry.WeightFiltration
