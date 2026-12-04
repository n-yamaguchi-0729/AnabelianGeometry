/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.BoundaryInertia.CurveCuspCyclotomicAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.OpenCurves.CurveInertiaMetabelianNormalizer
public import Nyll.ProCGroups.GroupTheory.ArithmeticNormalizerCyclotomic
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualUniversalProperty

/-! # The entire original arithmetic cusp normalizer acts cyclotomically

The source is an actual rational cusp. Its geometric inertia self-normalizer
and chosen arithmetic lifts are constructed from the curve. The result is the
full normalizer equation and open Galois image required by retained-cover
recognition, with neither condition assumed.
-/

public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory.PreGaloisCategory SchemeTheory EtaleFundamentalGroups.Inertia
open EtaleFundamentalGroups AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients ProCGroups.Completion
open AnabelianGeometry.GeometricFundamentalGroup

namespace AnabelianGeometry.WeightFiltration
attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower
  placeConstantAmbientTower proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactActualNormalizerKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

section SourceChart

open scoped RatFunc
attribute [local instance] Polynomial.algebra

local instance (priority := 2000) actualNormalizerActionSMulRatFunc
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

local instance actualNormalizerActionCurve : IsCurveOver κ (RatFunc κ) :=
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
/-- The actual rational cusp supplies a closed arithmetic inertia image with
open normalizer label image and the full original cyclotomic normalizer action. -/
theorem actual_rationalCusp_metabelian_full_normalizer_cyclotomic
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
    let xi := ((Limits.pullback (specMap k κ) (i ≫ c) : Scheme)).genericExtensionMorphism Ω
    let q := arithmeticFundamentalGroupHom k κ (i ≫ c)
      (xi ≫ Limits.pullback.snd (specMap k κ) (i ≫ c))
    let E := geometricProPMetabelianKernelEquiv k κ X₁ (i ≫ c) xi ell
    let ι := (ContinuousMonoidHom.subtype
      (arithmeticProPMetabelianProjection ell q).toMonoidHom.ker).comp
        (ContinuousMonoidHom.toContinuousMonoidHom E)
    let psi := (proPMetabelianMk ell (Aut (fiber xi))).comp
      (boundaryPlaceInertiaLift M j hj hfield Q p)
    let I := psi.toMonoidHom.range.map ι.toMonoidHom
    IsClosed (I : Set (ArithmeticProPMetabelianQuotient ell q)) ∧
      (Subgroup.normalizer (I : Set _)).map
        (arithmeticProPMetabelianProjection ell q).toMonoidHom = ⊤ ∧
      IsOpen ((Subgroup.normalizer (I : Set _)).map
        (arithmeticProPMetabelianProjection ell q).toMonoidHom : Set Gal(κ/k)) ∧
      ∀ γ ∈ Subgroup.normalizer (I : Set _), ∀ t,
        ι (psi (primeToRootsCoefficientMap κ κ
          (arithmeticProPMetabelianProjection ell q γ).toRingHom t)) =
            γ * ι (psi t) * γ⁻¹ := by
  intro xi q E ι psi I
  let G := Aut (fiber xi)
  let P := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G
  let π : G →ₜ* P := ContinuousMonoidHom.quotientMk
    (proCResidualCore (FiniteGroupClass.pGroup ell) G)
  have hι : Function.Injective ι := fun _ _ h => E.injective (Subtype.ext h)
  have hrange : ι.toMonoidHom.range =
      (arithmeticProPMetabelianProjection ell q).toMonoidHom.ker := by
    ext a
    constructor
    · rintro ⟨z, rfl⟩
      exact (E z).property
    · intro ha
      exact ⟨E.symm ⟨a, ha⟩, congrArg Subtype.val (E.apply_symm_apply ⟨a, ha⟩)⟩
  have hπmax : IsMaximalProCQuotient (FiniteGroupClass.pGroup ell) π.toMonoidHom :=
    isMaximalProCQuotient_residualCore
      (FiniteGroupClass.pGroup_formation ell) (FiniteGroupClass.pGroup_hereditary ell)
  obtain ⟨w, hwp⟩ := exists_ne p
  have hgeomrange : psi.toMonoidHom.range =
      ((genericPlaceInertia (Limits.pullback (specMap k κ) (i ≫ c)) p.val (Q p)).map
        π.toMonoidHom).map (toMaxSolvQuot P 2) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨π (boundaryPlaceInertiaLift M j hj hfield Q p t),
        ⟨boundaryPlaceInertiaLift M j hj hfield Q p t,
          (boundaryPlaceInertiaLift_range M j hj hfield Q p).le ⟨t, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨g, ⟨a, ha, rfl⟩, rfl⟩
      obtain ⟨t, ht⟩ := (boundaryPlaceInertiaLift_range M j hj hfield Q p).ge ha
      exact ⟨t, congrArg (fun v : G => toMaxSolvQuot P 2 (π v)) ht⟩
  have hself : Subgroup.normalizer (psi.toMonoidHom.range : Set _) = psi.toMonoidHom.range :=
    (congrArg (fun J : Subgroup (MaxSolvQuot P 2) => Subgroup.normalizer J.carrier)
      hgeomrange).trans
      ((curve_metabelian_boundaryInertia_self_normalizing M j hj hfield
        p w hwp.symm (Q p) ell P π hπmax).trans hgeomrange.symm)
  let iFull := fundamentalGroupHom (Limits.pullback.snd (specMap k κ) (i ≫ c)) xi
  let qout := arithmeticProPMetabelianMk ell q
  let psiA := qout.comp (iFull.comp (boundaryPlaceInertiaLift M j hj hfield Q p))
  have heval (t : (primeToRootsSystem κ κ).inverseLimit) : ι (psi t) = psiA t :=
    geometricProPMetabelianKernelEquiv_apply_mk k κ X₁ (i ≫ c) xi ell
      (boundaryPlaceInertiaLift M j hj hfield Q p t)
  have hI : I = psiA.toMonoidHom.range := by
    ext a
    constructor
    · rintro ⟨z, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, (heval t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨psi t, ⟨t, rfl⟩, heval t⟩
  have hlifts (σ : Gal(κ/k)) : ∃ a : ArithmeticProPMetabelianQuotient ell q,
      a ∈ Subgroup.normalizer (I : Set _) ∧
        arithmeticProPMetabelianProjection ell q a = σ ∧
        ∀ t, ι (psi (primeToRootsCoefficientMap κ κ σ.toRingHom t)) =
          a * ι (psi t) * a⁻¹ := by
    obtain ⟨a, ha, hqa, hact⟩ := actual_rationalCusp_metabelian_normalizer_cyclotomic
      k κ c i M eC heC j hj hproj hbase hfield Q V hV hπ e0 hchart p hord
        jgeom jarith hchartpoint hpoint hbasearith hthree₁ ell σ
    refine ⟨a, ?_, hqa, ?_⟩
    · exact Eq.mpr (congrArg (fun J : Subgroup (ArithmeticProPMetabelianQuotient ell q) =>
        a ∈ Subgroup.normalizer (J : Set _)) hI) ha
    · intro t
      exact (heval _).trans ((hact t).trans
        (congrArg (fun z : ArithmeticProPMetabelianQuotient ell q => a * z * a⁻¹)
          (heval t).symm))
  have htop : (Subgroup.normalizer (I : Set _)).map
      (arithmeticProPMetabelianProjection ell q).toMonoidHom = ⊤ := by
    apply top_unique
    intro σ _
    obtain ⟨a, ha, hqa, _⟩ := hlifts σ
    exact ⟨a, ha, hqa⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · exact hI.symm ▸ psiA.continuous.isClosedMap.isClosed_range
  · rw [htop]
    exact isOpen_univ
  · exact normalizer_action_of_geometric_self_normalizing
      (arithmeticProPMetabelianProjection ell q).toMonoidHom ι.toMonoidHom hι hrange
      psi.toMonoidHom hself
      (fun σ => primeToRootsCoefficientMap κ κ σ.toRingHom) hlifts

end SourceChart
end AnabelianGeometry.WeightFiltration
