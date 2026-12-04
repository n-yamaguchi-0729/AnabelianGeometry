/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCompleteDVRNativeSpecialization

/-! # The native marked specialization on the chosen fibres -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory AlgebraicGeometry.SmoothProperCurve
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame AlgebraicCurve
open AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open AnabelianGeometry.ArithmeticIsomorphisms
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

universe u v

/-- The abelian, primary and mixed maps for the same marked specialization,
with the original arithmetic Frobenius witness. -/
structure MarkedDVRNativeSpecializationMaps
    {G U H P R C : Type u} {Γ : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [Group H] [TopologicalSpace H] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [Group Γ] [TopologicalSpace Γ]
    [Group R] [TopologicalSpace R] [Group C] [TopologicalSpace C]
    (p : ℕ) [Fact p.Prime] (sigma : Set ℕ) (π : P →ₜ* Γ) [CompactSpace π.ker]
    (q : H →ₜ* G) (g : H →ₜ* P) (β : H →ₜ* R) (ι : R →ₜ* C) (α : U →ₜ* R)
    (d : U ≃ₜ* U) (γ : Γ) where
  /-- Abelian restriction from the pointed relative open. -/
  abelianRestriction : R →ₜ* TopologicalAbelianization G
  /-- Primary restriction from the pointed relative proper curve. -/
  primaryRestriction : C →ₜ* AbelianProPQuotient p G
  /-- Mixed specialization of the chosen generic geometric group. -/
  mixed : MixedAbelianProSigma.Quotient (G := U) sigma →ₜ*
    MixedAbelianProSigma.Quotient (G := G) sigma
  /-- The closed representative formula for the abelian restriction. -/
  abelian_apply (z : H) :
    abelianRestriction (β z) = TopologicalAbelianization.mk G (q z)
  /-- The actual compatibility with the primary restriction. -/
  primary_apply (z : R) :
    (primaryQuotientPair p (TopologicalAbelianization G) (abelianRestriction z)).1 =
      primaryRestriction (ι z)
  /-- The mixed specialization is surjective. -/
  mixed_surjective : Function.Surjective mixed
  /-- Finite quotient factorization along the same mixed specialization. -/
  factorsFinite : FiniteSpecializationFactorCriterion mixed
  /-- The full abelian specialization is surjective. -/
  abelian_surjective : Function.Surjective
    (TopologicalAbelianization.lift (abelianRestriction.comp α))
  /-- Its kernel is pro-primary. -/
  abelian_kernel_primary : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
    (TopologicalAbelianization.lift (abelianRestriction.comp α)).ker
  /-- The abelian kernel is contained in the prime-to-primary residual. -/
  abelian_kernel_le : (TopologicalAbelianization.lift (abelianRestriction.comp α)).ker ≤
    proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ)
      (TopologicalAbelianization U)
  /-- The original mixed map induces this abelian specialization. -/
  mixed_abelian :
    (TopologicalAbelianization.map mixed).comp
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
      (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp
        (TopologicalAbelianization.lift (abelianRestriction.comp α))
  /-- The native arithmetic lift uses the same mixed map and points. -/
  arithmeticLift : ClosedMixedFibreArithmeticLift sigma π q g mixed d γ

section

variable {E L : Type} [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Algebra E L]
  (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [IsAlgClosed (IsLocalRing.ResidueField R)] [Algebra R L] [IsScalarTower R E L]
  (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
  {C W : Scheme} [ConnectedSpace W] [IsIntegral C] [IsNormalIntegral C] [IsLocallyNoetherian C]
  (c : C ⟶ Spec (.of R)) [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
  (Q : C.Opens) [Nonempty Q] (hQ : (Q : Set C) = (I.support : Set C)ᶜ)

local notation "κ" => IsLocalRing.ResidueField R
local notation "η" => Spec.algebraMap R L
local notation "s" => Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
local notation "V₀" => (pullback s (Q.ι ≫ c) : Scheme)
local notation "b" => pullback.snd s (Q.ι ≫ c)

include I hQ in
/-- The chosen pointed specialization supplies all three maps and its native Frobenius lift. -/
theorem nonempty_splitMarkedDVR_nativeSpecializationMaps
    (k : Type) [Field k] [Finite k] [CharP k p] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ] [IsGalois k κ]
    {Y X : Scheme} [IsIntegral Y] [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (d : Y ⟶ Spec (.of k)) [IsProper d] [SmoothOfRelativeDimension 1 d]
    [GeometricallyIntegral d] (i : X ⟶ Y) [IsOpenImmersion i]
    (Jₛ : V₀ ≅ pullback (Spec.algebraMap k κ) (i ≫ d))
    (Jη : W ≅ pullback η (Q.ι ≫ c))
    (a : W ⟶ (Q : Scheme)) (ha : a = Jη.hom ≫ pullback.snd η (Q.ι ≫ c))
    (σ : Gal(κ/k)) (Fη : W ≅ W) (Fₛ : V₀ ≅ V₀) (F₀ : (Q : Scheme) ≅ Q) (F : C ≅ C)
    (hη : Fη.hom ≫ a = a ≫ F₀.hom) (hs : Fₛ.hom ≫ b = b ≫ F₀.hom)
    (h₀ : F₀.hom ≫ Q.ι = Q.ι ≫ F.hom)
    (hFₛ : Fₛ.hom ≫ Jₛ.hom =
      Jₛ.hom ≫ (coefficientBaseChangeIso k κ (i ≫ d) σ).hom)
    {T : Type} [Finite T] (m : T → SchemeHomOver (𝟙 (Spec (.of R))) c) (j₀ : T)
    (hDisj : ∀ i j, i ≠ j → Disjoint (Set.range (m i).val) (Set.range (m j).val))
    (hRange : (Set.range Q.ι)ᶜ = ⋃ j, Set.range (m j).val)
    {D : RelativePic0Designation R c}
    (hD : RepresentsRelSubPic c (m j₀) (algEquivZeroCut c (m j₀)) D)
    [Smooth D.toBase] [IsProper D.toBase]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ W)
    (sigma : Set ℕ) (hp : p ∉ sigma) :
    let β := Spec.algebraMap k κ
    let Z := pullback d β
    let dₛ := pullback.snd d β
    let jₛ := coefficientModelMap β d i ≫ (pullbackSymmetry β d).hom
    let _ : IsIntegral Z := isIntegral_pullback_Spec_field k d β
    let _ : IsProper dₛ := inferInstanceAs (IsProper (pullback.snd d β))
    let _ : SmoothOfRelativeDimension 1 dₛ :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
        (IsPullback.of_hasPullback d β) inferInstance
    ∀ [IsIntegral V₀] [IsNormalIntegral V₀] [IsLocallyNoetherian V₀]
      [IsNormalIntegral Z] (e : Z ≅ pullback c s) (j : V₀ ⟶ Z)
      [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j],
      Jₛ.hom ≫ jₛ = j → b ≫ Q.ι = j ≫ e.hom ≫ pullback.fst c s →
    let y := Scheme.genericExtensionMorphism V₀ (SeparableClosure (Scheme.functionField V₀))
    let yₛ := y ≫ Jₛ.hom
    let bₛ := pullback.snd β (i ≫ d)
    let π := tameArithmeticProjection k κ d i (yₛ ≫ bₛ)
    let P := ArithmeticQuotient sigma π.ker
    let πσ : P →ₜ* Gal(κ/k) := arithmeticProjection sigma π
    let _ : πσ.ker.Normal := MonoidHom.normal_ker πσ.toMonoidHom
    let q := tameProjection dₛ j y
    ∀ (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
      (tη : fiber (x ≫ Fη.hom) ≅ fiber x) (_tₛ : fiber (y ≫ Fₛ.hom) ≅ fiber y),
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let g := (tameProjection d i (yₛ ≫ bₛ)).comp
      ((fundamentalGroupHom bₛ yₛ).comp (fundamentalGroupHom Jₛ.hom y))
    let Φη := FullOuterEquiv.schemeIsoGroupEquiv x x Fη (pullbackFiberIso Fη.hom x ≪≫ tη)
    Nonempty (MarkedDVRNativeSpecializationMaps p sigma π q g
      (fundamentalGroupHom b y) (fundamentalGroupHom Q.ι (y ≫ b)) α Φη σ⁻¹) := by
  intro β Z dₛ jₛ hZ hDProper hDSmooth hV hVNorm hVNoeth hZNorm e j hOpen hQc hQs hj hSquare
    y yₛ bₛ π P πσ hNormal q t tη tₛ α g Φη
  have h := exists_splitMarkedDVR_specializations_with_arithmeticAction R p c I Q hQ
    k d i Jₛ Jη a ha σ Fη Fₛ F₀ F hη hs h₀ hFₛ m j₀ hDisj hRange hD x sigma hp
  obtain ⟨r, rp, sp, hr, hpr, hsurj, hFin, hAb, hPrimary, hKer, hSq, ⟨native⟩⟩ :=
    h e j hj hSquare t tη tₛ
  exact ⟨⟨r, rp, sp, hr, hpr, hsurj, hFin, hAb, hPrimary, hKer, hSq, native⟩⟩

end

end AnabelianGeometry.WeightFiltration
