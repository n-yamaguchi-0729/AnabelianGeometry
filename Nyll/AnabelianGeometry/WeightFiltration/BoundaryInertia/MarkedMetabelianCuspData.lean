/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.CurveMetabelianNormalizerAction
public import Nyll.AnabelianGeometry.WeightFiltration.TransportedCuspArithmeticData
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence

/-! # Actual marked arithmetic isomorphisms transport the original cusp tests

Both arithmetic and geometric groups are the original curve quotients. The
geometric equivalence is derived by restricting the marked arithmetic map to
its actual kernels. The original rational source cusp supplies the complete
normalizer/cyclotomic data for the retained-cover target test, without a lift
to an isomorphism of the full fundamental groups.
-/

public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory.PreGaloisCategory SchemeTheory EtaleFundamentalGroups.Inertia
open EtaleFundamentalGroups AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration
attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower
  placeConstantAmbientTower proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactMarkedCuspKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

section SourceChart

open scoped RatFunc
attribute [local instance] Polynomial.algebra

local instance (priority := 2000) markedCuspSourceSMulRatFunc
    {A E : Type*} [CommSemiring A] [Field E]
    [Algebra A (RatFunc E)] : SMul A (RatFunc E) :=
  (inferInstance : Algebra A (RatFunc E)).toSMul

variable
    (k κ : Type) [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ]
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

local instance markedCuspSourceCurve : IsCurveOver κ (RatFunc κ) :=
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



variable (X₂ : Scheme) [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (f₂ : X₂ ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (specMap k κ) f₂ : Scheme)]
    {Ω₂ : Type} [Field Ω₂] [IsSepClosed Ω₂]
    (xi₂ : Spec (.of Ω₂) ⟶ Limits.pullback (specMap k κ) f₂)

include eC heC hproj hbase hV hj hfield in
/-- A marked map of the actual arithmetic metabelian curve groups supplies the
actual target candidate and all its normalizer tests from the original source cusp. -/
theorem actual_marked_metabelian_cusp_normalizer_data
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
    (ell : ℕ) [Fact ell.Prime] :
    let xi₁ := ((Limits.pullback (specMap k κ) (i ≫ c) : Scheme)).genericExtensionMorphism Ω
    let q₁ := arithmeticFundamentalGroupHom k κ (i ≫ c)
      (xi₁ ≫ Limits.pullback.snd (specMap k κ) (i ≫ c))
    let q₂ := arithmeticFundamentalGroupHom k κ f₂
      (xi₂ ≫ Limits.pullback.snd (specMap k κ) f₂)
    ∀ (Φ : ArithmeticProPMetabelianQuotient ell q₁ ≃ₜ*
        ArithmeticProPMetabelianQuotient ell q₂)
      (hΦ : ∀ γ, arithmeticProPMetabelianProjection ell q₂ (Φ γ) =
        arithmeticProPMetabelianProjection ell q₁ γ),
    let E₁ := geometricProPMetabelianKernelEquiv k κ X₁ (i ≫ c) xi₁ ell
    let E₂ := geometricProPMetabelianKernelEquiv k κ X₂ f₂ xi₂ ell
    let eΔ := (E₁.trans (kernelContinuousMulEquiv Φ
      (arithmeticProPMetabelianProjection ell q₁).toMonoidHom
      (arithmeticProPMetabelianProjection ell q₂).toMonoidHom hΦ)).trans E₂.symm
    let i₁ := (ContinuousMonoidHom.subtype
      (arithmeticProPMetabelianProjection ell q₁).toMonoidHom.ker).comp
        (ContinuousMonoidHom.toContinuousMonoidHom E₁)
    let i₂ := (ContinuousMonoidHom.subtype
      (arithmeticProPMetabelianProjection ell q₂).toMonoidHom.ker).comp
        (ContinuousMonoidHom.toContinuousMonoidHom E₂)
    let f₁ := (proPMetabelianMk ell (Aut (fiber xi₁))).comp
      (boundaryPlaceInertiaLift M j hj hfield Q p)
    let psi := eΔ.toMonoidHom.comp f₁.toMonoidHom
    ∃ J : ClosedSubgroup (ArithmeticProPMetabelianQuotient ell q₂),
      (J : Subgroup _) = (f₁.toMonoidHom.range.map i₁.toMonoidHom).map Φ.toMonoidHom ∧
      (J : Subgroup _) = psi.range.map i₂.toMonoidHom ∧
      (Subgroup.normalizer (J : Set _)).map
        (arithmeticProPMetabelianProjection ell q₂).toMonoidHom = ⊤ ∧
      IsOpen ((Subgroup.normalizer (J : Set _)).map
        (arithmeticProPMetabelianProjection ell q₂).toMonoidHom : Set Gal(κ/k)) ∧
      ∀ γ ∈ Subgroup.normalizer (J : Set _), ∀ t,
        i₂ (psi (primeToRootsCoefficientMap κ κ
          (arithmeticProPMetabelianProjection ell q₂ γ).toRingHom t)) =
            γ * i₂ (psi t) * γ⁻¹ := by
  intro xi₁ q₁ q₂ Φ hΦ E₁ E₂ eΔ i₁ i₂ f₁ psi
  have heval (v) : i₂ (eΔ v) = Φ (i₁ v) :=
    congrArg Subtype.val (E₂.apply_symm_apply
      ((kernelContinuousMulEquiv Φ
        (arithmeticProPMetabelianProjection ell q₁).toMonoidHom
        (arithmeticProPMetabelianProjection ell q₂).toMonoidHom hΦ) (E₁ v)))
  obtain ⟨_hclosed, hfull, _hopen, hcycl⟩ :=
    actual_rationalCusp_metabelian_full_normalizer_cyclotomic k κ c i M eC heC
      j hj hproj hbase hfield Q V hV hπ e0 hchart p hord
        jgeom jarith hchartpoint hpoint hbasearith hthree₁ ell
  have hfull' (σ : Gal(κ/k)) : ∃ γ,
      γ ∈ Subgroup.normalizer (f₁.toMonoidHom.range.map i₁.toMonoidHom : Set _) ∧
        arithmeticProPMetabelianProjection ell q₁ γ = σ :=
    hfull.ge (Subgroup.mem_top σ)
  exact transported_originalRoots_arithmetic_data Φ eΔ i₁ i₂
    (arithmeticProPMetabelianProjection ell q₁).toMonoidHom
    (arithmeticProPMetabelianProjection ell q₂).toMonoidHom heval hΦ
    f₁.toMonoidHom.range f₁ rfl
    (fun σ => primeToRootsCoefficientMap κ κ σ.toRingHom) hfull' hcycl

end SourceChart
end AnabelianGeometry.WeightFiltration
