/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.ArithmeticMetabelianKernel
public import Nyll.AnabelianGeometry.WeightFiltration.ActualRationalCuspIntrinsicData

/-!
# Original rational cusp action in the actual arithmetic metabelian quotient

The actual full-group cusp theorem constructs the arithmetic lifts and the original
root-parameter action. Mapping those same elements into the actual geometrically pro-p
metabelian quotient retains their Galois labels, their normalization of the original inertia
image, and their exact cyclotomic action. No normalizer or cyclotomic-equivariance statement
is an input.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve
open CategoryTheory.PreGaloisCategory SchemeTheory EtaleFundamentalGroups.Inertia
open EtaleFundamentalGroups AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace ProCGroups.ProC

/-- The original arithmetic group maps to its geometrically pro-p metabelian quotient. -/
def arithmeticProPMetabelianMk
    (p : ℕ) [Fact p.Prime]
    {P Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] :
    P →ₜ* ArithmeticProPMetabelianQuotient p π :=
  (arithmeticMetabelianMk (arithmeticProPProjection p π).toMonoidHom.ker).comp
    (arithmeticProPMk p π.toMonoidHom.ker)

/-- The two geometric reductions retain the actual original Galois label. -/
@[simp] theorem arithmeticProPMetabelianProjection_mk
    (p : ℕ) [Fact p.Prime]
    {P Γ : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [Group Γ] [TopologicalSpace Γ]
    (π : P →ₜ* Γ) [CompactSpace π.toMonoidHom.ker] (x : P) :
    arithmeticProPMetabelianProjection p π (arithmeticProPMetabelianMk p π x) = π x := rfl

end ProCGroups.ProC

namespace AnabelianGeometry.WeightFiltration
attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower
  placeConstantAmbientTower

private theorem metabelianCusp_map_conj
    {A B : Type*} [Group A] [Group B] (f : A →* B) (a x : A) :
    f (a * x * a⁻¹) = f a * f x * (f a)⁻¹ := by
  rw [map_mul, map_mul, map_inv]

local instance compactMetabelianCuspKernel
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ] (π : P →ₜ* Γ) :
    CompactSpace π.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

section SourceChart

open scoped RatFunc
attribute [local instance] Polynomial.algebra

local instance (priority := 2000) actualMetabelianCuspSMulRatFunc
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

local instance actualMetabelianCuspCurve : IsCurveOver κ (RatFunc κ) :=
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
/-- Every original Galois element has an actual metabelian arithmetic lift normalizing
this same rational cusp image and acting by its original cyclotomic root action. -/
theorem actual_rationalCusp_metabelian_normalizer_cyclotomic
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
    let ι := fundamentalGroupHom (Limits.pullback.snd (specMap k κ) (i ≫ c)) xi
    let q := arithmeticFundamentalGroupHom k κ (i ≫ c)
      (xi ≫ Limits.pullback.snd (specMap k κ) (i ≫ c))
    let qout := arithmeticProPMetabelianMk ell q
    let psi := qout.comp (ι.comp (boundaryPlaceInertiaLift M j hj hfield Q p))
    ∀ σ : Gal(κ/k), ∃ γ : ArithmeticProPMetabelianQuotient ell q,
      γ ∈ Subgroup.normalizer (psi.toMonoidHom.range : Set _) ∧
        arithmeticProPMetabelianProjection ell q γ = σ ∧
        ∀ t, psi (primeToRootsCoefficientMap κ κ σ.toRingHom t) =
          γ * psi t * γ⁻¹ := by
  intro xi ι q qout psi
  obtain ⟨_hinj, _hself, J, hJ, hfull, _hopen, hcycl⟩ :=
    actual_rationalCusp_intrinsic_cyclotomic_data k κ c i M eC heC j hj hproj hbase
      hfield Q V hV hπ e0 hchart p hord jgeom jarith hchartpoint hpoint hbasearith hthree₁
  have hmap : (J : Subgroup _).map qout.toMonoidHom = psi.toMonoidHom.range := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hJ.le hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨ι (boundaryPlaceInertiaLift M j hj hfield Q p t),
        hJ.ge ⟨boundaryPlaceInertiaLift M j hj hfield Q p t, ⟨t, rfl⟩, rfl⟩, rfl⟩
  intro σ
  obtain ⟨γ, hγ, hlabel⟩ := hfull.ge (Subgroup.mem_top σ)
  refine ⟨qout γ, ?_, hlabel, ?_⟩
  · rw [← hmap]
    exact Subgroup.le_normalizer_map qout.toMonoidHom ⟨γ, hγ, rfl⟩
  · intro t
    have hlabelQ : q γ = σ := hlabel
    calc
      psi (primeToRootsCoefficientMap κ κ σ.toRingHom t) =
          psi (primeToRootsCoefficientMap κ κ (q γ).toRingHom t) :=
        congrArg (fun s : Gal(κ/k) =>
          psi (primeToRootsCoefficientMap κ κ s.toRingHom t)) hlabelQ.symm
      _ = qout (γ * ι (boundaryPlaceInertiaLift M j hj hfield Q p t) * γ⁻¹) :=
        congrArg qout (hcycl γ hγ t)
      _ = qout γ * psi t * (qout γ)⁻¹ :=
        metabelianCusp_map_conj qout.toMonoidHom γ
          (ι (boundaryPlaceInertiaLift M j hj hfield Q p t))

end SourceChart
end AnabelianGeometry.WeightFiltration
