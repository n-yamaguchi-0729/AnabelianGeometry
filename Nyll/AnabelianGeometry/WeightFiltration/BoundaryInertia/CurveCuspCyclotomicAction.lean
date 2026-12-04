/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.ArithmeticMetabelianCuspAction
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianConjugation
public import Nyll.EtaleFundamentalGroups.Inertia.PrimeToRootsPadicAction

/-! # Actual cusp generators and cyclotomic geometric conjugation

The original rational cusp supplies an arithmetic lift with the prescribed
Galois label. Its actual conjugation on the original geometric pro-p metabelian
curve group raises every element of the same original inertia parameter to the
cyclotomic p-adic power. This supplies the generator-action input of conjugacy
rigidity from the original geometry.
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
  placeConstantAmbientTower proCResidualCore_isClosed

local instance curveCuspResidualTotallyDisconnected
    (ell : ℕ) [Fact ell.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace (G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G) :=
  totallyDisconnectedSpace_quotient_closedNormal _ (proCResidualCore_isClosed _ _)

local instance curveCuspMetabelianTotallyDisconnected
    (ell : ℕ) [Fact ell.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    TotallyDisconnectedSpace
      (MaxSolvQuot (G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G) 2) :=
  totallyDisconnectedSpace_quotient_closedNormal _
    (topDerivedTop_isClosedInst (G := G ⧸ proCResidualCore (FiniteGroupClass.pGroup ell) G)
      (m := 2))

local instance compactCurveCuspKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

section SourceChart

open scoped RatFunc
attribute [local instance] Polynomial.algebra

local instance (priority := 2000) actualCurveCuspSMulRatFunc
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

local instance actualCurveCuspCurve : IsCurveOver κ (RatFunc κ) :=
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

include eC heC hproj hbase hV in
/-- The same actual rational cusp and actual arithmetic lift give cyclotomic
powering on its original geometric metabelian inertia, with no action premise. -/
theorem actual_rationalCusp_geometricMetabelian_cyclotomic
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
    let psi := (proPMetabelianMk ell (Aut (fiber xi))).comp
      (boundaryPlaceInertiaLift M j hj hfield Q p)
    ∀ σ : Gal(κ/k), ∃ γ : ArithmeticProPMetabelianQuotient ell q,
      arithmeticProPMetabelianProjection ell q γ = σ ∧
        ∀ t, geometricProPMetabelianConjugation k κ X₁ (i ≫ c) xi ell γ (psi t) =
          padicPowerHom ell (proPMetabelian_hasPGroupOpenNormalBasis ell (Aut (fiber xi)))
            (psi t) (Multiplicative.ofAdd (cyclotomicCharacter κ ell σ.toRingEquiv : ℤ_[ell])) := by
  intro xi q psi σ
  obtain ⟨γ, _hnormalizer, hlabel, haction⟩ :=
    actual_rationalCusp_metabelian_normalizer_cyclotomic k κ c i M eC heC j hj hproj hbase
      hfield Q V hV hπ e0 hchart p hord jgeom jarith hchartpoint hpoint hbasearith hthree₁ ell σ
  refine ⟨γ, hlabel, ?_⟩
  intro t
  let e := geometricProPMetabelianKernelEquiv k κ X₁ (i ≫ c) xi ell
  let ι := fundamentalGroupHom (Limits.pullback.snd (specMap k κ) (i ≫ c)) xi
  let qout := arithmeticProPMetabelianMk ell q
  have heval (s : (primeToRootsSystem κ κ).inverseLimit) :
      (e (psi s) : ArithmeticProPMetabelianQuotient ell q) =
        qout (ι (boundaryPlaceInertiaLift M j hj hfield Q p s)) :=
    geometricProPMetabelianKernelEquiv_apply_mk k κ X₁ (i ≫ c) xi ell
      (boundaryPlaceInertiaLift M j hj hfield Q p s)
  have hroot : geometricProPMetabelianConjugation k κ X₁ (i ≫ c) xi ell γ (psi t) =
      psi (primeToRootsCoefficientMap κ κ σ.toRingHom t) := by
    apply e.injective
    apply Subtype.ext
    calc
      (e (geometricProPMetabelianConjugation k κ X₁ (i ≫ c) xi ell γ (psi t)) :
          ArithmeticProPMetabelianQuotient ell q) = γ * e (psi t) * γ⁻¹ :=
        geometricProPMetabelianConjugation_apply k κ X₁ (i ≫ c) xi ell γ (psi t)
      _ = γ * qout (ι (boundaryPlaceInertiaLift M j hj hfield Q p t)) * γ⁻¹ :=
        congrArg (fun z : ArithmeticProPMetabelianQuotient ell q => γ * z * γ⁻¹) (heval t)
      _ = qout (ι (boundaryPlaceInertiaLift M j hj hfield Q p
          (primeToRootsCoefficientMap κ κ σ.toRingHom t))) := (haction t).symm
      _ = e (psi (primeToRootsCoefficientMap κ κ σ.toRingHom t)) := (heval _).symm
  exact hroot.trans (primeToRoots_coefficient_eq_padicPower κ κ ell
    (proPMetabelian_hasPGroupOpenNormalBasis ell (Aut (fiber xi))) psi σ.toRingEquiv t)

end SourceChart
end AnabelianGeometry.WeightFiltration
