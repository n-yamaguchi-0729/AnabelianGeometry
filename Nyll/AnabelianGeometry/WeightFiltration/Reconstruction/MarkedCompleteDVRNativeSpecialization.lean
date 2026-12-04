/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedNativeSpecializationAction

public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRMixedFibreComparison
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRRelativeTameMixedCompactifications
public import Nyll.AnabelianGeometry.WeightFiltration.MarkedCompleteDVRProperPrimaryUniqueness

/-! # The mixed, abelian and arithmetic comparisons of the same marked completion -/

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

/-- The arithmetic lift on a closed fibre, together with the geometric
kernel identification induced by the same pointed projection. -/
structure ClosedMixedFibreArithmeticLift
    {G H U P : Type u} {Γ : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [Group H] [TopologicalSpace H] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [Group Γ] [TopologicalSpace Γ]
    (sigma : Set ℕ) (π : P →ₜ* Γ) [CompactSpace π.ker]
    (q : H →ₜ* G) (g : H →ₜ* P)
    (sp : MixedAbelianProSigma.Quotient (G := U) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma)
    (d : U ≃ₜ* U) (γ : Γ) where
  /-- The geometric tame group as the kernel of the original residue projection. -/
  geometricEquiv : G ≃ₜ* π.ker
  /-- The kernel identification comes from the original pointed projection. -/
  geometricEquiv_apply : ∀ v, (geometricEquiv (q v) : P) = g v
  /-- The residue arithmetic lift of the specified Frobenius label. -/
  lift : ArithmeticQuotient sigma π.ker
  /-- The specified arithmetic label of the residue lift. -/
  label : arithmeticProjection sigma π lift = γ
  /-- The conjugation action intertwines the chosen mixed specialization. -/
  intertwines :
    let E := (MixedAbelianProSigma.congr sigma geometricEquiv).trans
      (arithmeticGeometricKernelEquiv sigma π)
    ∀ v, E (sp (MixedAbelianProSigma.congr sigma d v)) =
      MulAut.conjNormal lift (E (sp v))

private theorem nonempty_closedMixedFibreArithmeticLift_of_exists
    {G H U P : Type u} {Γ : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]
    [Group H] [TopologicalSpace H] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [Group Γ] [TopologicalSpace Γ]
    (sigma : Set ℕ) (π : P →ₜ* Γ) [CompactSpace π.ker]
    (q : H →ₜ* G) (g : H →ₜ* P)
    (sp : MixedAbelianProSigma.Quotient (G := U) sigma →ₜ*
      MixedAbelianProSigma.Quotient (G := G) sigma)
    (d : U ≃ₜ* U) (γ : Γ)
    (h : ∃ (e : G ≃ₜ* π.ker), (∀ v, (e (q v) : P) = g v) ∧
      let E := (MixedAbelianProSigma.congr sigma e).trans (arithmeticGeometricKernelEquiv sigma π)
      ∃ z : ArithmeticQuotient sigma π.ker, arithmeticProjection sigma π z = γ ∧
        ∀ v, E (sp (MixedAbelianProSigma.congr sigma d v)) =
          MulAut.conjNormal z (E (sp v))) :
    Nonempty (ClosedMixedFibreArithmeticLift sigma π q g sp d γ) := by
  obtain ⟨e, he, z, hz, hAction⟩ := h
  exact ⟨⟨e, he, z, hz, hAction⟩⟩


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
/-- The same chosen relative lifts give the full mixed and abelian
specializations and the arithmetic Frobenius comparison. The primary lift
and its representative formula are retained for the inertia calculation. -/
theorem exists_splitMarkedDVR_specializations_with_arithmeticAction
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
    let G := π₁ᵗ(dₛ, j, y)
    let q := tameProjection dₛ j y
    ∀ (t : fiber (x ≫ a) ≅ fiber (y ≫ b))
      (tη : fiber (x ≫ Fη.hom) ≅ fiber x) (_tₛ : fiber (y ≫ Fₛ.hom) ≅ fiber y),
    let α := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t)).comp
      (fundamentalGroupHom a x)
    let Δη := MixedAbelianProSigma.Quotient (G := π₁ᵉᵗ(x)) sigma
    let g := (tameProjection d i (yₛ ≫ bₛ)).comp
      ((fundamentalGroupHom bₛ yₛ).comp (fundamentalGroupHom Jₛ.hom y))
    let Φη := FullOuterEquiv.schemeIsoGroupEquiv x x Fη (pullbackFiberIso Fη.hom x ≪≫ tη)
    ∃ (r : π₁ᵉᵗ(y ≫ b) →ₜ* TopologicalAbelianization G)
      (rₚ : π₁ᵉᵗ((y ≫ b) ≫ Q.ι) →ₜ* AbelianProPQuotient p G)
      (sp : Δη →ₜ* MixedAbelianProSigma.Quotient (G := G) sigma),
      (∀ v, r (fundamentalGroupHom b y v) = TopologicalAbelianization.mk G (q v)) ∧
      (∀ v, (primaryQuotientPair p (TopologicalAbelianization G) (r v)).1 =
        rₚ (fundamentalGroupHom Q.ι (y ≫ b) v)) ∧
      let f := TopologicalAbelianization.lift (r.comp α)
      Function.Surjective sp ∧ FiniteSpecializationFactorCriterion sp ∧
      Function.Surjective f ∧ HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) f.ker ∧
      f.ker ≤ proCResidualCore (FiniteGroupClass.sigmaGroup (Set.singleton p)ᶜ)
        (TopologicalAbelianization (π₁ᵉᵗ(x))) ∧
      (TopologicalAbelianization.map sp).comp
          (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)) =
        (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)).comp f ∧
      Nonempty (ClosedMixedFibreArithmeticLift sigma π q g sp Φη σ⁻¹) := by
  intro β Z dₛ jₛ hZ hDProper hDSmooth hV hVNorm hVNoeth hZNorm e j hOpen hQc hQs hj hSquare
    y yₛ bₛ π P πσ hNormal G q t tη tₛ α Δη g Φη
  let _ : Algebra κ Z.functionField := (baseToFunctionField dₛ).toAlgebra
  let M := CurveModel.ofSmoothProperCurve dₛ
  let _ : IsNormalIntegral M.C := hZNorm
  let eM : M.C ≅ pullback c s := e
  let jM : V₀ ⟶ M.C := j
  let _ : IsOpenImmersion jM := hOpen
  let _ : QuasiCompact jM := hQc
  let _ : QuasiSeparated jM := hQs
  have hSquareM : b ≫ Q.ι = jM ≫ eM.hom ≫ pullback.fst c s := hSquare
  have hModel := exists_markedCompleteDVR_mixedAndAbelianSpecialization_of_sourceIso
    R p c I Q hQ x M eM Jη a ha
  have hPicard := hModel jM hSquareM (ε := m j₀) (D := D) hD m j₀ hDisj hRange
  have hRel := hPicard t sigma hp
  obtain ⟨r, rₚ, u, sp, hr, hPrimary, _, hu, hAb, hsp, hSurj, hFin,
    hf, hProP, hKer, hAbSq, _, hUnique⟩ := hRel
  let _ : IsIntegral (Q : Scheme) := isIntegral_of_isOpenImmersion Q.ι
  let _ : GeometricallyConnected c := by
    constructor
    intro K _ g Z f₁ f₂ hPB
    let _ : IsIntegral Z := GeometricallyIntegral.geometrically_isIntegral g f₁ f₂ hPB
    infer_instance
  let _ : ConnectedSpace (pullback η (Q.ι ≫ c) : Scheme) :=
    Jη.hom.homeomorph.connectedSpace_iff.mp (inferInstance : ConnectedSpace W)
  have hbd : ((Set.range Q.ι)ᶜ).Nonempty := by
    let z := IsLocalRing.closedPoint (↥R)
    refine ⟨(m j₀).val z, ?_⟩
    rw [hRange]
    exact Set.mem_iUnion.mpr ⟨j₀, z, rfl⟩
  let _ : Nonempty I.subscheme := by
    rw [Scheme.Opens.range_ι, hQ, compl_compl, ← I.range_subschemeι] at hbd
    obtain ⟨_, z, _⟩ := hbd
    exact ⟨z⟩
  have hProper := surjective_closedOpen_to_properCompleteDVR (R := R) c M eM jM b Q.ι hSquareM
  have hp' : p ∉ (Set.singleton p)ᶜ := fun h => h (Set.mem_singleton p)
  have hPrimeTo := (abelianProSigmaMap_markedCompleteDVR_closed_bijective
    R p c I Q hQ (x ≫ Jη.hom) y (Set.singleton p)ᶜ hp').surjective
  have hspMk (v : π₁ᵉᵗ(x)) :
      sp (MixedAbelianProSigma.mk sigma v) = u (t.conjAut (fundamentalGroupHom a x v)) :=
    DFunLike.congr_fun hsp v
  have hNative := exists_closedNativeSpecializedArithmeticLift k κ (C := Y) (X := X) (V := V₀)
    d i p j Jₛ hj σ Fₛ hFₛ (U := W) (O := Q) (D := C)
    a b Q.ι Fη F₀ F hη hs h₀ (Ω := Ω) x t tη tₛ hProper hPrimeTo
  have hAbNative := hNative r rₚ hr hPrimary
  have hMixedNative := hAbNative sigma u hu hAb hUnique sp hspMk
  have hAction := nonempty_closedMixedFibreArithmeticLift_of_exists sigma π q g sp Φη σ⁻¹
    hMixedNative
  exact ⟨r, rₚ, sp, hr, hPrimary, hSurj, hFin, hf, hProP, hKer, hAbSq, hAction⟩

end

end AnabelianGeometry.WeightFiltration
