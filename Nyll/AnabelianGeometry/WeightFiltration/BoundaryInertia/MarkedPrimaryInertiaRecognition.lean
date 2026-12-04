/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.MarkedMetabelianCuspData
public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.RetainedCandidateBoundaryIntersection
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurvePrimitiveInertiaImages

/-!
# Original marked arithmetic maps preserve primary abelian cusp lines

The marked map supplies its actual geometric-kernel equivalence and the transported original
roots candidate. Source and target primitive generators come from the actual curves. The
retained-cover tests, compact boundary intersection, and primitive-line comparison therefore
prove equality of original primary inertia images. No full fundamental-group lift, freeness,
relative test, or inertia correspondence is assumed.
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
      (j.functionFieldMap hj).comp M.ffEquiv.toRingHom)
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
        (j₂.functionFieldMap hj₂).comp M₂.ffEquiv.toRingHom)
    (hbase₂ : j₂ ≫ M₂.toBase = Limits.pullback.fst (specMap k κ) (jX₂ ≫ c₂))
    (Q₂ : ∀ q : M₂.openBoundaryPlaces j₂,
      Ideal (normalizationCommAlgCat q.val.toValuationSubring Ω₂))
    [∀ q, (Q₂ q).IsMaximal]

include eC heC hproj hbase hV hj hfield hj₂ hfield₂ hbase₂ in
/-- Every source rational cusp is carried to an original target primary
abelian inertia image by the actual equivalence induced by a marked arithmetic map. -/
theorem actual_marked_primary_inertia_image_recognition
    (hπ : DenseRange (eC.hom ≫ Limits.pullback.fst c (specMap k κ)))
    (e0 : RatFunc k ≃+* C.functionField)
    (hchart : ∀ x : RatFunc k,
      (eC.hom ≫ Limits.pullback.fst c (specMap k κ)).functionFieldMap hπ (e0 x) =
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
    ∃ q : M₂.openBoundaryPlaces j₂,
      (((genericPlaceInertia (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)
          p.val (Q p)).map π₁.toMonoidHom).map
            (TopologicalAbelianization.mk _)).map α.toMonoidHom =
        (genericPlaceInertia (Limits.pullback (specMap k κ) (jX₂ ≫ c₂) : Scheme)
          q.val (Q₂ q)).map ((TopologicalAbelianization.mkₜ _).comp π₂).toMonoidHom := by
  intro xi₁ xi₂ q₁ q₂ Φ hΦ E₁ E₂ eΔ α π₁ π₂
  let P := Aut (fiber xi₁) ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) (Aut (fiber xi₁))
  let R := Aut (fiber xi₂) ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) (Aut (fiber xi₂))
  have hπ₁ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π₁.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  have hπ₂ : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π₂.toMonoidHom :=
    isMaximalProCQuotient_residualCore (FiniteGroupClass.pGroup_formation ell)
      (FiniteGroupClass.pGroup_hereditary ell)
  obtain ⟨w, hw⟩ := exists_ne p
  obtain ⟨I, μ, hcard, hμ, i₀, hgenμ⟩ :=
    exists_freeProPBasis_generating_boundaryInertia M j hj hfield p w (Ne.symm hw)
      (Q p) ell P π₁ hπ₁
  let : Finite I := Cardinal.lt_aleph0_iff_finite.mp (by
    rw [hcard]
    exact Cardinal.natCast_lt_aleph0)
  let : Fintype (M₂.openBoundaryPlaces j₂) := (M₂.openBoundaryPlaces_finite j₂).fintype
  let : Nontrivial (M₂.openBoundaryPlaces j₂) := Fintype.one_lt_card_iff_nontrivial.mp (by
    have h : 1 < Nat.card (M₂.openBoundaryPlaces j₂) := by omega
    simpa only [Nat.card_eq_fintype_card] using h)
  let sourceLift := boundaryPlaceInertiaLift M j hj hfield Q p
  let sourceRoots := (proPMetabelianMk ell (Aut (fiber xi₁))).comp sourceLift
  let psi := eΔ.toMonoidHom.comp sourceRoots.toMonoidHom
  let ι₂ := (ContinuousMonoidHom.subtype
    (arithmeticProPMetabelianProjection ell q₂).toMonoidHom.ker).comp
      (ContinuousMonoidHom.toContinuousMonoidHom E₂)
  obtain ⟨J, _hsourceJ, _hpsiJ, _hfull, hN, hcycl⟩ :=
    actual_marked_metabelian_cusp_normalizer_data k κ c i M eC heC j hj hproj hbase
      hfield Q V hV X₂ (jX₂ ≫ c₂) xi₂ hπ e0 hchart p hord jgeom jarith
      hchartpoint hpoint hbasearith hthree₁ ell Φ hΦ
  let β := (arithmeticMetabelianMk (arithmeticProPProjection ell q₂).toMonoidHom.ker).comp
    (arithmeticProPMk ell q₂.toMonoidHom.ker)
  have hβsurj : Function.Surjective β :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have hβ (γ) : arithmeticProPMetabelianProjection ell q₂ (β γ) = q₂ γ := rfl
  have hι₂ : Function.Injective ι₂ := Subtype.val_injective.comp E₂.injective
  have hdiagram (g : Aut (fiber xi₂)) :
      β (fundamentalGroupHom (Limits.pullback.snd (specMap k κ) (jX₂ ≫ c₂)) xi₂ g) =
        ι₂ (toMaxSolvQuot R 2 (π₂ g)) :=
    (geometricProPMetabelianKernelEquiv_apply_mk k κ X₂ (jX₂ ≫ c₂) xi₂ ell g).symm
  let z := α (TopologicalAbelianization.mk P (μ i₀))
  have hz : z ≠ 1 := by
    intro h
    apply actualFreeProPAbelian_basis_ne_one hμ i₀
    exact α.injective (h.trans (map_one α).symm)
  let S := (genericPlaceInertia (Limits.pullback (specMap k κ) (i ≫ c) : Scheme)
    p.val (Q p)).map π₁.toMonoidHom
  have hsourceAb : (S.map (TopologicalAbelianization.mk P)).map α.toMonoidHom =
      (Subgroup.zpowers z).topologicalClosure := by
    calc
      (S.map (TopologicalAbelianization.mk P)).map α.toMonoidHom =
          (((Subgroup.zpowers (μ i₀)).topologicalClosure).map
            (TopologicalAbelianization.mk P)).map α.toMonoidHom :=
        congrArg (fun T : Subgroup P =>
          (T.map (TopologicalAbelianization.mk P)).map α.toMonoidHom) hgenμ.symm
      _ = ((Subgroup.zpowers (TopologicalAbelianization.mk P (μ i₀))).topologicalClosure).map
          α.toMonoidHom := congrArg (fun T => T.map α.toMonoidHom)
        (ContinuousMonoidHom.map_closure_zpowers (TopologicalAbelianization.mkₜ P) (μ i₀))
      _ = (Subgroup.zpowers z).topologicalClosure :=
        ContinuousMonoidHom.map_closure_zpowers
          (ContinuousMonoidHom.toContinuousMonoidHom α) (TopologicalAbelianization.mk P (μ i₀))
  have hpsiAb : (metabelianAbelianProjection R).toMonoidHom.comp psi =
      α.toMonoidHom.comp ((TopologicalAbelianization.mk P).comp
        (π₁.toMonoidHom.comp sourceLift.toMonoidHom)) := by
    apply MonoidHom.ext
    intro t
    change metabelianAbelianProjection R
        (eΔ (toMaxSolvQuot P 2 (π₁ (sourceLift t)))) =
      α (TopologicalAbelianization.mk P (π₁ (sourceLift t)))
    exact (metabelianInducedAbelianEquiv_projection eΔ _).symm
  have hrange : ((metabelianAbelianProjection R).toMonoidHom.comp psi).range =
      (S.map (TopologicalAbelianization.mk P)).map α.toMonoidHom := by
    have hrP : (π₁.toMonoidHom.comp sourceLift.toMonoidHom).range = S :=
      (MonoidHom.range_comp π₁.toMonoidHom sourceLift.toMonoidHom).trans
        (congrArg (fun T : Subgroup (Aut (fiber xi₁)) => T.map π₁.toMonoidHom)
          (boundaryPlaceInertiaLift_range M j hj hfield Q p))
    have hrAb := (MonoidHom.range_comp (TopologicalAbelianization.mk P)
      (π₁.toMonoidHom.comp sourceLift.toMonoidHom)).trans
        (congrArg (fun T : Subgroup P => T.map (TopologicalAbelianization.mk P)) hrP)
    have hrA := (MonoidHom.range_comp α.toMonoidHom
      ((TopologicalAbelianization.mk P).comp
        (π₁.toMonoidHom.comp sourceLift.toMonoidHom))).trans
          (congrArg (fun T : Subgroup (TopologicalAbelianization P) =>
            T.map α.toMonoidHom) hrAb)
    exact (congrArg MonoidHom.range hpsiAb).trans hrA
  have hgen : (Subgroup.zpowers z).topologicalClosure =
      ((metabelianAbelianProjection R).toMonoidHom.comp psi).range :=
    hsourceAb.symm.trans hrange.symm
  have hinter := retainedCandidate_nontrivial_primary_inertia_intersection
    k κ c₂ jX₂ M₂ j₂ hj₂ hfield₂ hbase₂ Q₂ ell π₂ hπ₂ β hβsurj
    (arithmeticProPMetabelianProjection ell q₂) hβ ι₂ hι₂ hdiagram psi z hgen J hN hcycl hz
  obtain ⟨q, hq⟩ := primary_boundary_line_eq_of_nontrivial_intersection
    M₂ j₂ hj₂ hfield₂ Q₂ ell hμ i₀ α π₂ hπ₂ hinter
  exact ⟨q, hsourceAb.trans hq⟩

end AnabelianGeometry.WeightFiltration
