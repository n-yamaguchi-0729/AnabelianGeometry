/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedStrictMarkedModelGeometry
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FixedCompletedMarkedGenericProjection
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.FixedCompletedMarkedResidueSquare
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.LiteralCompletedMixedSpecialization
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalClosedGeometricTameComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalOpenMixedSpecializationTransport

/-! # The mixed criterion on an original punctured marked curve -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open AlgebraicGeometry.SmoothProperCurve IsLocalRing ProCGroups ProCGroups.ProC
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

/-- Given the fixed generic and residue comparisons of the completed strict
DVR, a nonempty finite étale boundary has the mixed criterion on the original
geometric generic and closed opens. The two source schemes and their marked
compactifications are the literal original base changes. -/
theorem exists_originalMarkedOpenMixedSpecialization_of_completedCoefficients
    {A E K L : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    [Field E] [CharZero E] [Field K] [CharZero K] [IsAlgClosed K] [Algebra A K]
    [Field L] [IsAlgClosed L] [Algebra K L] [Algebra E L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (maximalIdeal R)] [IsAdicComplete (maximalIdeal R) R]
    [Algebra R L] [IsScalarTower R E L]
    [Algebra (ResidueField A) (ResidueField R)] [IsAlgClosed (ResidueField R)]
    [IsAlgClosure (ResidueField A) (ResidueField R)]
    [IsSepClosure (ResidueField A) (ResidueField R)]
    (i : A →+* R) [IsLocalHom i]
    (hη : (algebraMap R L).comp i = (algebraMap K L).comp (algebraMap A K))
    (hκ : algebraMap (ResidueField A) (ResidueField R) = ResidueField.map i)
    {C : Scheme} (c : C ⟶ Spec (.of A)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyConnected c] (I : C.IdealSheafData) [IsFiniteEtale (I.subschemeι ≫ c)]
    [Nonempty I.subscheme] (r : ℕ) [CharP (ResidueField A) r]
    (sigma : Set ℕ) (hr : r = 0 ∨ r ∉ sigma) :
    let O := I.supportComplement
    let η₀ := Spec.algebraMap A K
    let f := O.ι ≫ c
    let X := Limits.pullback η₀ f
    let κ := ResidueField R
    let s₀ := Spec.map (CommRingCat.ofHom (residue A))
    let β := Spec.algebraMap (ResidueField A) κ
    let cₛ := Limits.pullback.fst s₀ c
    let iₛ := coefficientModelMap s₀ c O.ι
    let Z := Limits.pullback cₛ β
    let dₛ := Limits.pullback.snd cₛ β
    let Y := Limits.pullback β (iₛ ≫ cₛ)
    let jₛ := coefficientModelMap β cₛ iₛ ≫ (pullbackSymmetry β cₛ).hom
    ∃ (_ : IsIntegral Z) (_ : IsIntegral Y) (_ : IsOpenImmersion jₛ)
      (Ω Λ : Type) (_ : Field Ω) (_ : IsSepClosed Ω) (_ : Field Λ) (_ : IsSepClosed Λ)
      (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Λ) ⟶ Y)
      (sp : MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma →ₜ*
        MixedAbelianProSigma.Quotient (G := π₁ᵗ(dₛ, jₛ, y)) sigma),
      Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp := by
  intro O η₀ f X κ s₀ β cₛ iₛ Z dₛ Y jₛ
  let b₀ := Spec.map (CommRingCat.ofHom i)
  let D := Limits.pullback c b₀
  let d := Limits.pullback.snd c b₀
  let B := I.comap (Limits.pullback.fst c b₀)
  let Q := B.supportComplement
  let q := Q.ι ≫ d
  let η := Spec.algebraMap R L
  let W := Limits.pullback η q
  let s := Spec.map (CommRingCat.ofHom (residue R))
  let V := Limits.pullback s q
  obtain ⟨hD, hDP, hDS, hDConn, hDG, hDNorm, hDNoeth, hQ, hB, T, hT, m, hm, _, hRange⟩ :=
    completedStrictMarkedModel_geometry R i c I
  let : IsIntegral D := hD
  let : IsProper d := hDP
  let : SmoothOfRelativeDimension 1 d := hDS
  let : GeometricallyConnected d := hDConn
  let : GeometricallyIntegral d := hDG
  let : IsNormalIntegral D := hDNorm
  let : IsLocallyNoetherian D := hDNoeth
  let : Nonempty Q := hQ
  let : IsFiniteEtale (B.subschemeι ≫ d) := hB
  let : Nonempty B.subscheme := nonempty_comapBoundary_of_nonempty i c I
  let e₀ := RingEquiv.refl (ResidueField A)
  have hκ' : (algebraMap (ResidueField A) κ).comp e₀.toRingHom = ResidueField.map i := hκ
  obtain ⟨a, E, J₀, hQCart, _, hVcomp, _, _, hPair, _⟩ :=
    exists_fixed_completedMarkedResidueSquare i e₀ hκ' c I
  let Eₛ : Limits.pullback d s ≅ Z := E
  let J : V ≅ Y := J₀
  obtain ⟨P, hP, _⟩ := exists_fixed_completedMarkedGenericProjection i hη c I a hQCart
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : GeometricallyIntegral c := Smooth.geometricallyIntegral_of_geometricallyConnected c
  have hSupport : (B.support : Set D) = ⋃ t, Set.range (m t) := by
    rw [← hRange, Scheme.Opens.range_ι]
    change (B.support : Set D) = ((B.support : Set D)ᶜ)ᶜ
    exact (compl_compl _).symm
  let : Nonempty W := nonempty_relativeOpenFibre_of_splitBoundary
    d B m hm hSupport Q rfl η
  let : Nonempty V := nonempty_relativeOpenFibre_of_splitBoundary
    d B m hm hSupport Q rfl s
  let Cη := Limits.pullback η₀ c
  let cη := Limits.pullback.fst η₀ c
  let iη := coefficientModelMap η₀ c O.ι
  let jW := coefficientModelMap η d Q.ι
  let jV := coefficientModelMap s d Q.ι ≫ (pullbackSymmetry s d).hom
  let j := J.hom ≫ jₛ
  let : IsIntegral Cη := GeometricallyIntegral.isIntegral_of_subsingleton cη
  let : IsIntegral (Limits.pullback η d : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Limits.pullback.fst η d)
  let : IsIntegral (Limits.pullback s d : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Limits.pullback.fst s d)
  let : IsOpenImmersion iη := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback η₀ c O.ι).flip inferInstance
  let : IsOpenImmersion jW := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback η d Q.ι).flip inferInstance
  let : IsOpenImmersion (coefficientModelMap s d Q.ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback s d Q.ι).flip inferInstance
  let : IsOpenImmersion jV := inferInstanceAs
    (IsOpenImmersion (coefficientModelMap s d Q.ι ≫ (pullbackSymmetry s d).hom))
  let : IsIntegral W := isIntegral_of_isOpenImmersion jW
  let : IsIntegral V := isIntegral_of_isOpenImmersion jV
  let : Nonempty X := ⟨P (Classical.choice (inferInstance : Nonempty W))⟩
  let : IsIntegral X := isIntegral_of_isOpenImmersion iη
  let : IsProper cη := inferInstanceAs (IsProper (Limits.pullback.fst η₀ c))
  let : SmoothOfRelativeDimension 1 cη :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst η₀ c))
  let : CompactSpace Cη := QuasiCompact.compactSpace_of_compactSpace cη
  let : IsLocallyNoetherian Cη := LocallyOfFiniteType.isLocallyNoetherian cη
  let : IsNoetherian Cη := ⟨⟩
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace iη
  let : IsProper cₛ := inferInstanceAs (IsProper (Limits.pullback.fst s₀ c))
  let : SmoothOfRelativeDimension 1 cₛ :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst s₀ c))
  let : GeometricallyIntegral cₛ :=
    inferInstanceAs (GeometricallyIntegral (Limits.pullback.fst s₀ c))
  let : IsIntegral (Limits.pullback s₀ c : Scheme) :=
    GeometricallyIntegral.isIntegral_of_subsingleton cₛ
  let : IsOpenImmersion iₛ := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (coefficientBaseChange_isPullback s₀ c O.ι).flip inferInstance
  let : Nonempty (Limits.pullback s₀ f : Scheme) := by
    let y := J.hom (Classical.choice (inferInstance : Nonempty V))
    exact ⟨Limits.pullback.snd β (iₛ ≫ cₛ) y⟩
  let : IsIntegral (Limits.pullback s₀ f : Scheme) := isIntegral_of_isOpenImmersion iₛ
  let : CompactSpace (Limits.pullback s₀ c : Scheme) :=
    QuasiCompact.compactSpace_of_compactSpace cₛ
  let : IsLocallyNoetherian (Limits.pullback s₀ c : Scheme) :=
    LocallyOfFiniteType.isLocallyNoetherian cₛ
  let : IsNoetherian (Limits.pullback s₀ c : Scheme) := ⟨⟩
  let : CompactSpace (Limits.pullback s₀ f : Scheme) :=
    QuasiCompact.compactSpace_of_compactSpace iₛ
  let : QuasiSeparatedSpace (Limits.pullback s₀ f : Scheme) := inferInstance
  let : IsIntegral Z := isIntegral_pullback_Spec_field (ResidueField A) cₛ β
  let : IsProper dₛ := inferInstanceAs (IsProper (Limits.pullback.snd cₛ β))
  let : SmoothOfRelativeDimension 1 dₛ :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd cₛ β))
  let : Smooth dₛ := SmoothOfRelativeDimension.smooth 1 dₛ
  let : IsNormalIntegral Z := Smooth.isNormalIntegral_of_isIntegral dₛ
  let : IsOpenImmersion (coefficientModelMap β cₛ iₛ) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (coefficientBaseChange_isPullback β cₛ iₛ).flip inferInstance
  let : IsOpenImmersion jₛ := inferInstanceAs
    (IsOpenImmersion (coefficientModelMap β cₛ iₛ ≫ (pullbackSymmetry β cₛ).hom))
  let : Nonempty Y := ⟨J.hom (Classical.choice (inferInstance : Nonempty V))⟩
  let : IsIntegral Y := isIntegral_of_isOpenImmersion jₛ
  let : IsOpenImmersion J.hom := IsOpenImmersion.of_isIso J.hom
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (J.hom ≫ jₛ))
  let : IsNormalIntegral V := IsNormalIntegral.of_isOpenImmersion j
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian dₛ
  let : IsLocallyNoetherian V := isLocallyNoetherian_of_isOpenImmersion j
  let : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace dₛ
  let : IsNoetherian Z := ⟨⟩
  let : CharP κ r := charP_of_injective_ringHom (algebraMap (ResidueField A) κ).injective r
  let x := W.genericExtensionMorphism (SeparableClosure W.functionField)
  let y := V.genericExtensionMorphism (SeparableClosure V.functionField)
  let : IsIntegral (Q : Scheme) := isIntegral_of_isOpenImmersion Q.ι
  obtain ⟨t⟩ :=
    nonempty_fiber_iso (x ≫ Limits.pullback.snd η q) (y ≫ Limits.pullback.snd s q)
  have hPair' : jV ≫ Eₛ.hom = j := hPair
  have hSquare : Limits.pullback.snd s q ≫ Q.ι = j ≫ Eₛ.inv ≫ Limits.pullback.fst d s := by
    calc
      _ = jV ≫ Limits.pullback.fst d s := hVcomp.symm
      _ = (jV ≫ Eₛ.hom) ≫ Eₛ.inv ≫ Limits.pullback.fst d s := by
        symm
        exact (Category.assoc jV Eₛ.hom (Eₛ.inv ≫ Limits.pullback.fst d s)).trans
          (congrArg (fun a => jV ≫ a) (Eₛ.hom_inv_id_assoc (Limits.pullback.fst d s)))
      _ = _ := congrArg (fun f => f ≫ Eₛ.inv ≫ Limits.pullback.fst d s) hPair'
  obtain ⟨u, sp, hU, hSp, hSurj, hCrit⟩ :=
    exists_completedDVR_tameMixedSpecialization_of_finiteEtale_boundary
      R d B Q rfl x dₛ Eₛ.symm j hSquare r sigma hr t
  obtain ⟨A, _⟩ :=
    exists_originalClosedGeometricTameEquiv_of_openComparison (ResidueField A) κ
      cₛ iₛ j J rfl
  have hBase : iη ≫ cη = Limits.pullback.fst η₀ f := Limits.pullback.lift_fst _ _ _
  have hP' : IsPullback (Limits.pullback.fst η q) P (Spec.algebraMap K L) (iη ≫ cη) :=
    hBase.symm ▸ hP
  obtain ⟨_, S, _, _, hSurjS, hCritS⟩ :=
    exists_originalOpenMixedSpecialization_of_completedComparison sigma K L
      cη iη P (Limits.pullback.fst η q) hP' x (x ≫ P) (Iso.refl _) A sp hSurj hCrit
  exact ⟨inferInstance, inferInstance, inferInstance, _, _, inferInstance, inferInstance,
    inferInstance, inferInstance, x ≫ P, y ≫ J.hom, S, hSurjS, hCritS⟩

end AnabelianGeometry.WeightFiltration
