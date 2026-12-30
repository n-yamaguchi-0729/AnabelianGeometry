/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedGeometryWithPicard
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedFrobeniusPointedAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedFrobeniusComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedInertiaConsumer
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedMarkedProjectionComparison
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedClosedMarkedBoundaryCard
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedCompleteDVRNativeSpecialization

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedCurveProjectionSquares
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedCurveAbelianSpecializationLift
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ClosedMarkedPairIso
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedOriginalGeometricGenus

/-! # Original geometric and arithmetic specialization at a completed marked model -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame IsLocalRing
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms AlgebraicCurve NeronModelInfra

namespace AnabelianGeometry.WeightFiltration

section

variable {A E L kₛ : Type} [CommRing A] [IsLocalRing A] [Field E] [Field L] [Field kₛ]
  (R : ValuationSubring E) [Algebra E L] [Algebra R L] [IsScalarTower R E L]
  [Algebra kₛ (ResidueField R)] [IsAlgClosure kₛ (ResidueField R)]
  [IsSepClosure kₛ (ResidueField R)]
  [IsSepClosure E L] [IsAlgClosed L]
  (i : A →+* R) (e : ResidueField A ≃+* kₛ)
  {C : Scheme} (c : C ⟶ Spec (.of A)) (I : C.IdealSheafData)

local notation "d₀" => Spec.map (CommRingCat.ofHom i)
local notation "s" => Spec.map (CommRingCat.ofHom (e.toRingHom.comp (residue A)))
local notation "r" => Spec.map (CommRingCat.ofHom (residue R))
local notation "β" => Spec.algebraMap kₛ (ResidueField R)
local notation "Cᵣ" => (pullback c d₀ : Scheme)
local notation "cᵣ" => pullback.snd c d₀
local notation "Q" => Scheme.IdealSheafData.supportComplement (I.comap (pullback.fst c d₀))
local notation "O" => ((Scheme.Opens.ι Q) ≫ cᵣ)
local notation "Cₛ" => (pullback s c : Scheme)
local notation "cₛ" => pullback.fst s c
local notation "Uₛ" => (pullback s (I.supportComplement.ι ≫ c) : Scheme)
local notation "iₛ" => coefficientModelMap s c I.supportComplement.ι
local notation "Z" => (pullback cₛ β : Scheme)
local notation "V" => (pullback r O : Scheme)
local notation "bRE" => Spec.algebraMap R E
local notation "bEL" => Spec.algebraMap E L
local notation "bRL" => Spec.algebraMap R L
local notation "Uη" => (pullback O bRE : Scheme)
local notation "iη" => (Iso.hom (pullbackSymmetry O bRE) ≫
  coefficientModelMap bRE cᵣ (Scheme.Opens.ι Q) ≫ Iso.hom (pullbackSymmetry bRE cᵣ))
local notation "gη" => iη ≫ pullback.snd cᵣ bRE
local notation "Wη" => (pullback bEL gη : Scheme)
local notation "wη" => pullback.fst bEL gη
local notation "aη" => pullback.snd bEL gη ≫ pullback.fst O bRE
local notation "jₛ" => coefficientModelMap β cₛ iₛ ≫ Iso.hom (pullbackSymmetry β cₛ)

/-- The arithmetic and geometric comparison for fixed marked closed and
generic fibres, with the full abelian map and the original Frobenius path. -/
@[expose] noncomputable def originalCompletedPointedFrobeniusWithOpenAt
    (J : V ≅ pullback β (iₛ ≫ cₛ))
    (G : CompletedMarkedClosedGeometry R i e c I (J.hom ≫ jₛ))
    (H : CompletedMarkedGenericGeometry (L := L) R i c I)
    (hDim : SmoothOfRelativeDimension 1 cᵣ)
    (hRL : bRL = bEL ≫ bRE)
    (k K F : Type) [Field k] [Field K] [Field F] [Algebra k K] [IsSepClosure k K]
    [Algebra F K] [Algebra K L] {X Xf : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) (fF : Xf ⟶ Spec (.of F))
    (uF : Xf ⟶ (I.supportComplement : Scheme)) (pF : Xf ⟶ X)
    [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
    (S : OriginalCompletedCurveProjectionSquares (I.supportComplement.ι ≫ c)
      d₀ (Spec.algebraMap F K) (Spec.algebraMap K L) bRL s r β fF uF pF
      (pullback.snd (Spec.algebraMap k K) f) (pullback.fst (Spec.algebraMap k K) f)
      O wη aη (iₛ ≫ cₛ) J)
    (p : ℕ) [Fact p.Prime] (sigma : Set ℕ) {T : Type} [Monoid T]
    (μ : T →* Gal(K/k)) (σ : Gal(K/k)) (φ : Gal(ResidueField R/kₛ)) : Prop := by
  let : SmoothOfRelativeDimension 1 cᵣ := hDim
  let : IsIntegral Cₛ := G.integralClosed
  let : IsProper cₛ := G.properClosed
  let : SmoothOfRelativeDimension 1 cₛ := G.smoothClosed
  let : GeometricallyIntegral cₛ := G.geomIntegralClosed
  let : IsOpenImmersion iₛ := G.openClosed
  let : IsIntegral Uₛ := G.integralOpenClosed
  let : CompactSpace Uₛ := G.compactOpenClosed
  let : QuasiSeparatedSpace Uₛ := G.separatedOpenClosed
  let : IsIntegral Z := G.integralGeometricClosed
  let : IsIntegral V := G.integralGeometricOpenClosed
  let dZ := pullback.snd cₛ β
  let : SmoothOfRelativeDimension 1 dZ := G.smoothGeometricClosed
  let j : V ⟶ Z := J.hom ≫ jₛ
  let : IsOpenImmersion j := G.openGeometricClosed
  let y := Scheme.genericExtensionMorphism V (SeparableClosure (Scheme.functionField V))
  let bₛ := pullback.snd β (iₛ ≫ cₛ)
  let πₛ := tameArithmeticProjection kₛ (ResidueField R) cₛ iₛ ((y ≫ J.hom) ≫ bₛ)
  let : IsIntegral (pullback cᵣ bRL : Scheme) := H.integralGeometricGeneric
  let : IsOpenImmersion iη := H.openGeneric
  let : IsIntegral Uη := H.integralOpenGeneric
  let : IsIntegral Wη := H.integralGeometricOpenGeneric
  let m := tameGenericMarking E L gη
  let Λ := SeparableClosure (Scheme.functionField Uη)
  let : Algebra (Scheme.functionField Wη) Λ := m.fieldAlgebra
  let z := Scheme.genericExtensionMorphism Wη Λ
  let jGeneric := descendedOpenEtaInclusion cᵣ bRE bRL hRL iη
  let : IsOpenImmersion jGeneric := descendedOpen_isOpenImmersion cᵣ bRE bRL hRL iη
  let : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵗ(dZ, j, y)) :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator π₁ᵗ(dZ, j, y))
      (Subgroup.isClosed_closedCommutator π₁ᵗ(dZ, j, y))
  let B := coefficientBaseChangeIso k K f σ
  exact ∃ (t : fiber (x ≫ B.hom) ≅ fiber x)
      (D : OriginalCompletedFrobeniusComparison k K f x p sigma μ πₛ σ⁻¹ φ⁻¹
        (T := π₁ᵗ(pullback.snd cᵣ bRL, jGeneric, z)) (U := π₁ᵗ(dZ, j, y))),
      Function.Surjective D.specializeAbelian ∧
        D.action = (MixedAbelianProSigma.congr sigma
          (FullOuterEquiv.schemeIsoGroupEquiv x x B
            (pullbackFiberIso B.hom x ≪≫ t))).toMulEquiv ∧
        Nonempty (CompletedCurveAbelianSpecializationLift aη (pullback.snd r O) S.original
          J z y x p πₛ (fundamentalGroupHom bₛ (y ≫ J.hom))
          (tameProjection cₛ iₛ ((y ≫ J.hom) ≫ bₛ)) D.geometricResidue D.specializeAbelian)

/-- Existence of the comparison at the chosen completed marked model. -/
@[expose] noncomputable def originalCompletedPointedFrobeniusWithOpenExists
    {M : Type} (m : M → (Spec (.of A) ⟶ C)) (hm : ∀ a, m a ≫ c = 𝟙 _)
    (hRL : bRL = bEL ≫ bRE)
    (k K F : Type) [Field k] [Field K] [Field F] [Algebra k K] [IsSepClosure k K]
    [Algebra F K] [Algebra K L] {X Xf : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) (fF : Xf ⟶ Spec (.of F))
    (uF : Xf ⟶ (I.supportComplement : Scheme)) (pF : Xf ⟶ X)
    [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
    (p : ℕ) [Fact p.Prime] (sigma : Set ℕ) {T : Type} [Monoid T]
    (μ : T →* Gal(K/k)) (σ : Gal(K/k)) (φ : Gal(ResidueField R/kₛ)) : Prop :=
  ∃ (J : V ≅ pullback β (iₛ ≫ cₛ))
    (gR : CompletedMarkedRelativeGeometry R i c I m hm)
    (gC : CompletedMarkedClosedGeometry R i e c I (J.hom ≫ jₛ))
    (gG : CompletedMarkedGenericGeometry (L := L) R i c I)
    (S : OriginalCompletedCurveProjectionSquares (I.supportComplement.ι ≫ c)
      d₀ (Spec.algebraMap F K) (Spec.algebraMap K L) bRL s r β fF uF pF
      (pullback.snd (Spec.algebraMap k K) f) (pullback.fst (Spec.algebraMap k K) f)
      O wη aη (iₛ ≫ cₛ) J),
    originalCompletedPointedFrobeniusWithOpenAt R i e c I J gC gG gR.smoothR hRL
      k K F f fF uF pF x S p sigma μ σ φ

end

section

variable {k K F A kₛ : Type} [Field k] [Field K] [Field F] [Field kₛ]
  [CommRing A] [IsLocalRing A] [Algebra A F]
  [Algebra k K] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
  [IsSepClosure k K] [IsAlgClosed K]
  (eₛ : ResidueField A ≃+* kₛ)

variable {X CX XF C₁A : Scheme}
  [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (cX : CX ⟶ Spec (.of k))
  [GeometricallyIntegral cX] (jX : X ⟶ CX) [IsOpenImmersion jX]
  [IsIntegral (pullback (Spec.algebraMap k K) (jX ≫ cX) : Scheme)]
  (markX : TameGenericMarking k K (jX ≫ cX))
  (gXF : XF ⟶ Spec (.of F)) (pXF : XF ⟶ X)
  (hFX : IsPullback gXF pXF (Spec.algebraMap k F) (jX ≫ cX))
  (c₁A : C₁A ⟶ Spec (.of A)) [IsProper c₁A]
  [SmoothOfRelativeDimension 1 c₁A] [GeometricallyConnected c₁A]
  (I₁ : C₁A.IdealSheafData) [IsFiniteEtale (I₁.subschemeι ≫ c₁A)]
  (u₁ : XF ⟶ (I₁.supportComplement : Scheme))
  (hCart₁ : IsPullback gXF u₁ (Spec.algebraMap A F) (I₁.supportComplement.ι ≫ c₁A))

variable
    {ι₁ : Type}
    (hHyper₁ : 2 < 2 * SmoothProperCurve.geometricGenus k cX + Nat.card ι₁)
    (n₁A : ι₁ → (Spec (.of A) ⟶ C₁A))
    (hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _)
    (hInj₁ : ∀ z : Spec (.of A), Function.Injective (fun j => n₁A j z))
    (hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (p ℓ : ℕ) [Fact p.Prime] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)

variable
    {E L : Type} [Field E] [Field L] [Algebra F E] [Algebra E L]
    [IsAlgClosed L] [IsSepClosure E L] [Algebra K L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R]
    [Algebra R L] [IsScalarTower R E L]
    [Fintype kₛ] [Algebra kₛ (IsLocalRing.ResidueField R)]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    [IsSepClosure kₛ (IsLocalRing.ResidueField R)]
    [IsAlgClosure kₛ (IsLocalRing.ResidueField R)]
    (i : A →+* R) [IsLocalHom i] (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (hRes : (algebraMap kₛ (IsLocalRing.ResidueField R)).comp (eₛ).toRingHom =
      IsLocalRing.ResidueField.map i)
    (hFrob :
      (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ (ResidueField R)).toRingEquiv =
        ResidueField.mapEquiv t)
    (hFixA : t.toRingHom.comp i = i)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    (σF : Gal(K/F))
    (hσF : α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σF.toRingHom)

local notation "s" => Spec.map (CommRingCat.ofHom (eₛ.toRingHom.comp (residue A)))
local notation "bR" => Spec.map (CommRingCat.ofHom i)
local notation "β" => Spec.algebraMap kₛ (ResidueField R)
local notation "r" => Spec.map (CommRingCat.ofHom (residue R))
local notation "bRE" => Spec.algebraMap R E
local notation "bEL" => Spec.algebraMap E L
local notation "bRL" => Spec.algebraMap R L
local notation "i₁ₛ" => coefficientModelMap s c₁A I₁.supportComplement.ι
local notation "c₁ₛ" => pullback.fst s c₁A
local notation "c₁R" => pullback.snd c₁A bR
local notation "B₁" => Scheme.IdealSheafData.comap I₁ (pullback.fst c₁A bR)
local notation "Q₁" => Scheme.IdealSheafData.supportComplement B₁
local notation "q₁R" => Scheme.Opens.ι Q₁ ≫ c₁R
local notation "cE₁" => pullback.snd c₁R bRE
local notation "iE₁" => Iso.hom (pullbackSymmetry q₁R bRE) ≫
  coefficientModelMap bRE c₁R (Scheme.Opens.ι Q₁) ≫ Iso.hom (pullbackSymmetry bRE c₁R)
local notation "W₁η" => (pullback bEL (iE₁ ≫ cE₁) : Scheme)
local notation "Z₁" => (pullback c₁ₛ β : Scheme)
local notation "V₁ₛ" => (pullback r q₁R : Scheme)
local notation "a₁η" => pullback.snd bEL (iE₁ ≫ cE₁) ≫ pullback.fst q₁R bRE
local notation "w₁η" => pullback.fst bEL (iE₁ ≫ cE₁)
local notation "U₁" => (pullback q₁R bRE : Scheme)

include hFX hCart₁ hHyper₁ hInj₁ hI₁ hℓ hℓp hRes hFrob hFixA hτ hα hσF
/-- The original mixed and abelian specialization over the chosen completed
valuation has the actual primary kernel and the two original Frobenius lifts. -/
theorem exists_oneCurveFrobeniusWithOpen
    [IsProper cX] [SmoothOfRelativeDimension 1 cX]
    [CharZero K] [Finite ι₁] [CharZero E] [CharZero L] [CharZero R] [IsFractionRing R E]
    [HenselianLocalRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharP kₛ p] [CharP (IsLocalRing.ResidueField R) p]
    (hFieldK : (algebraMap E L).comp (algebraMap F E) =
      (algebraMap K L).comp (algebraMap F K))
    (hGenericK : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A F)
    (hRL : Spec.algebraMap R L = Spec.algebraMap E L ≫ Spec.algebraMap R E)
    {J : Type} [Monoid J] (μO : J →* Gal(K/k))
    (inertia : J ≃* Gal(L/E))
    (hInertiaO : ∀ a z, inertia a (algebraMap K L z) = algebraMap K L (μO a z))
    (Vη : ValuationSubring L)
    [Algebra R Vη] [IsScalarTower R Vη L] [IsLocalHom (algebraMap R Vη)]
    [Algebra R (IsLocalRing.ResidueField Vη)] [IsScalarTower R Vη (IsLocalRing.ResidueField Vη)]
    [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    (hValuationInertia : Function.Surjective ((Vη.decompositionSubgroup E).subtype.comp
      (Vη.inertiaSubgroup E).subtype)) :
    let f := jX ≫ cX
    let b := Spec.algebraMap k K
    let Xbar := pullback b f
    let ΩX := SeparableClosure X.functionField
    have hIrrX : IrreducibleSpace Xbar :=
      @irreducibleSpace_of_isIntegral Xbar (originalGeometricOpen_isIntegral k K cX jX)
    let _ : Algebra Xbar.functionField ΩX := markX.fieldAlgebra
    let x := Xbar.genericExtensionMorphism ΩX
    let sigma : Set ℕ := {ℓ}
    let κ := IsLocalRing.ResidueField R
    let φ : Gal(κ/kₛ) := FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ
    let σO := σF.restrictScalars k
    have _ : ConnectedSpace Xbar := @IrreducibleSpace.connectedSpace Xbar _ hIrrX
    originalCompletedPointedFrobeniusWithOpenExists (A := A) (L := L)
      R i eₛ c₁A I₁ n₁A hn₁A hRL
      k K F f gXF u₁ pXF x p sigma μO σO φ := by
  intro f b Xbar ΩX hIrrX hΩX x sigma κ φ σO hConnX
  let hPrimeSigma : ∃ ell ∈ sigma, Nat.Prime ell := ⟨ℓ, Set.mem_singleton ℓ, hℓ⟩
  have hpSigma : p ∉ sigma := fun h => hℓp (Set.mem_singleton_iff.mp h).symm
  let μL := inertia.toMonoidHom
  obtain ⟨F₁, F₁₀, F₁η, F₁ₛ, J₁η, J₁ₛ, E₁ₛ, a₁R, P₁, hQ₁, ha₁R,
    hE₁ₛ, hClose₁, hJ₁ₛCoeff, hJ₁ₛOrig, hJ₁η, hJ₁ηCoeff, hOpen₁, hF₁₀, hFix₁₀,
    hF₁ηA, hF₁ηW, hF₁ₛ, hFJ₁ₛ, hP₁, hP₁Orig, hP₁Frob, hP₁Inertia,
    G₁R, G₁C, G₁G, hPicard₁⟩ :=
    exists_originalCompletedMarkedCurveGeometry_with_Picard R i eₛ hRes t τ α hFixA hτ hα
      φ hFrob σF hσF hGenericK c₁A I₁ gXF u₁ hCart₁ n₁A hn₁A hI₁ hInj₁
  refine ⟨J₁ₛ, G₁R, G₁C, G₁G, ?_⟩
  obtain ⟨intR, properR, smoothR, geomR, normalR, noethR, nonemptyR, etaleR, connR,
    hDisj, hComplement, hSupport⟩ := id G₁R
  obtain ⟨properS, smoothS, geomS, intS, openS, intOpenS, compactS, sepS, intZ, intV,
    properZ, smoothZ, normalZ, normalV, noethV, openV, compactV, sepV⟩ := id G₁C
  obtain ⟨intGeneric, normalGeneric, openEta, intU, compactU, sepU, intW, compactW⟩ := id G₁G
  let m₁R (j : ι₁) : SchemeHomOver (𝟙 (Spec (.of R))) c₁R :=
    ⟨baseChangeBoundarySection c₁A bR (n₁A j) (hn₁A j),
      baseChangeBoundarySection_snd c₁A bR (n₁A j) (hn₁A j)⟩
  have hIrrW₁ : IrreducibleSpace W₁η := @irreducibleSpace_of_isIntegral W₁η intW
  have : ConnectedSpace W₁η := @IrreducibleSpace.connectedSpace W₁η _ hIrrW₁
  let mark₁ := tameGenericMarking E L (iE₁ ≫ cE₁)
  have : IrreducibleSpace U₁ := @irreducibleSpace_of_isIntegral U₁ intU
  let Ω₁ := SeparableClosure (U₁).functionField
  let : Algebra (W₁η).functionField Ω₁ := mark₁.fieldAlgebra
  let x₁ : Spec (.of Ω₁) ⟶ W₁η := (W₁η).genericExtensionMorphism Ω₁
  let jGeneric := descendedOpenEtaInclusion c₁R bRE bRL hRL iE₁
  let : IsOpenImmersion jGeneric := descendedOpen_isOpenImmersion c₁R bRE bRL hRL iE₁
  have hIrrV₁ : IrreducibleSpace V₁ₛ := @irreducibleSpace_of_isIntegral V₁ₛ intV
  let y₁ := Scheme.genericExtensionMorphism V₁ₛ (SeparableClosure (V₁ₛ).functionField)
  let b₁s := pullback.snd r q₁R
  let j₁s := J₁ₛ.hom ≫ coefficientModelMap β c₁ₛ i₁ₛ ≫ (pullbackSymmetry β c₁ₛ).hom
  let : IsOpenImmersion j₁s := openV
  let : QuasiCompact j₁s := compactV
  let : QuasiSeparated j₁s := sepV
  let hIntQ₁ : IsIntegral (Q₁ : Scheme) := isIntegral_of_isOpenImmersion (Q₁).ι
  have : ConnectedSpace (Q₁ : Scheme) :=
    @IrreducibleSpace.connectedSpace _ _ (@irreducibleSpace_of_isIntegral (Q₁ : Scheme) hIntQ₁)
  have : ConnectedSpace V₁ₛ := @IrreducibleSpace.connectedSpace V₁ₛ _ hIrrV₁
  let t₁ := (nonempty_fiber_iso (x₁ ≫ a₁η) (y₁ ≫ b₁s)).some
  let t₁η := (nonempty_fiber_iso (x₁ ≫ F₁η.hom) x₁).some
  let t₁ₛ := (nonempty_fiber_iso (y₁ ≫ F₁ₛ.hom) y₁).some
  let yₛ₁ := y₁ ≫ J₁ₛ.hom
  let qₛ₁ := pullback.snd β (i₁ₛ ≫ c₁ₛ)
  let πₛ₁ := tameArithmeticProjection kₛ κ c₁ₛ i₁ₛ (yₛ₁ ≫ qₛ₁)
  let dZ₁ := pullback.snd c₁ₛ β
  have : IrreducibleSpace Z₁ := @irreducibleSpace_of_isIntegral Z₁ intZ
  let : Algebra κ (Z₁).functionField := (baseToFunctionField (K := κ) (C := Z₁) dZ₁).toAlgebra
  let MC₁ := CurveModel.ofSmoothProperCurve (k := κ) (C := Z₁) dZ₁
  let jC₁ : V₁ₛ ⟶ MC₁.C := j₁s
  let EC₁ : MC₁.C ≅ pullback c₁R r := E₁ₛ
  let : IsOpenImmersion jC₁ := openV
  let : QuasiCompact jC₁ := compactV
  let : QuasiSeparated jC₁ := sepV
  let : IsNormalIntegral MC₁.C := normalZ
  have hj₁Scalar : jC₁ ≫ MC₁.toBase = pullback.fst r q₁R := by
    change (J₁ₛ.hom ≫ (coefficientModelMap β c₁ₛ i₁ₛ ≫ (pullbackSymmetry β c₁ₛ).hom)) ≫
      pullback.snd c₁ₛ β = _
    simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, coefficientModelMap,
      pullback.lift_fst]
    exact hJ₁ₛCoeff
  have hBoundary₁ := natCard_completedClosedBoundary_of_splitSections c₁R r B₁
    (fun a => (m₁R a).val) (fun a => (m₁R a).property) hSupport
    hDisj MC₁ EC₁ jC₁ hE₁ₛ hClose₁ hj₁Scalar
  have hGenus₁ : SmoothProperCurve.geometricGenus k cX = genusFF κ (Z₁).functionField :=
    (geometricGenus_eq_of_completedOriginalOpen (K := K) (L := L) cX jX gXF pXF hFX
      c₁A I₁.supportComplement.ι u₁ (Spec.algebraMap A F) hCart₁ bR hGenericK s
      (completedDVR_residueSquare_of_residueMap i eₛ hRes)).trans
        (geometricGenus_eq_genusFF_baseChange kₛ c₁ₛ κ)
  have hType₁ : 2 < 2 * genusFF κ (Z₁).functionField + Nat.card (MC₁.openBoundaryPlaces jC₁) := by
    rw [← hGenus₁, hBoundary₁]
    exact hHyper₁
  let n₁E (a : ι₁) := baseChangeBoundarySection c₁R (Spec.algebraMap R E)
    (m₁R a).val (m₁R a).property
  have hn₁E a : n₁E a ≫ cE₁ = 𝟙 _ := baseChangeBoundarySection_snd c₁R (Spec.algebraMap R E)
    (m₁R a).val (m₁R a).property
  obtain ⟨_, _, _, hRange₁E, hDisj₁E⟩ :=
    splitBoundary_relativeMarkedOpen c₁R (Spec.algebraMap R E) B₁
      (fun a => (m₁R a).val) (fun a => (m₁R a).property) hSupport hDisj
  let : Smooth c₁R := SmoothOfRelativeDimension.smooth 1 c₁R
  obtain ⟨Baux, hAuxNonempty, hAuxEtale⟩ :=
    AnabelianGeometry.GeometricFundamentalGroup.exists_finiteEtale_auxiliaryMark_of_smoothProper
      (↥R) c₁R
  have hClosedForInertia₁ : b₁s ≫ (Q₁).ι = (jC₁ ≫ EC₁.hom) ≫ pullback.fst c₁R r :=
    hClose₁.symm.trans (Category.assoc _ _ _).symm
  have hPrimary₁ := originalMarkedPrimaryKernel_of_literalCompletedLift
    (R := ↥R) (E := E) (L := L) (C := pullback c₁A bR) (U := U₁)
    c₁R iE₁ Vη p Q₁ (F := (Z₁).functionField) MC₁ EC₁ jC₁ hClosedForInertia₁
    Baux hRL (T := ι₁) n₁E hn₁E hDisj₁E hRange₁E a₁η hOpen₁ mark₁
    k K (X := X) f (Λ := ΩX) x (J := J)
    μO μL inertia.surjective hValuationInertia
  obtain ⟨P₀₁, hP₀₁, hP₀Snd₁, hP₀Frob₁, hP₀Inertia₁,
      Mη₁, Aη₁, tProj₁, hAbMap₁, hAbComp₁, hGalois₁, hMixedAct₁⟩ :=
    exists_originalCompletedMarkedProjectionComparison
      sigma (k := k) (K := K) (F := F) (E := E) (L := L) hFieldK
      cX jX gXF (iE₁ ≫ cE₁) pXF hFX mark₁ markX P₁ hP₁ F₁η σF hP₁Frob hP₁Inertia
  let AB₁ := TopologicalAbelianization π₁ᵗ(dZ₁, j₁s, y₁)
  let : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵗ(dZ₁, j₁s, y₁)) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵗ(dZ₁, j₁s, y₁))
      (Subgroup.isClosed_closedCommutator π₁ᵗ(dZ₁, j₁s, y₁))
  let Result := OriginalCompletedFrobeniusComparison
    k K f x p sigma μO πₛ₁ σO⁻¹ φ⁻¹ (T := π₁ᵗ(pullback.snd c₁R bRL, jGeneric, x₁))
    (U := π₁ᵗ(dZ₁, j₁s, y₁))
  obtain ⟨r₁, rp₁, sp₁, hr₁, hp₁, hsp₁, hFin₁, hRawSurj₁,
    hRawProP₁, hRawKer₁, hRawAb₁, ⟨native₁⟩⟩ :=
    exists_splitMarkedDVR_specializations_with_arithmeticAction
      R p c₁R B₁ Q₁ rfl kₛ c₁ₛ i₁ₛ J₁ₛ J₁η a₁η hJ₁η.symm
      φ F₁η F₁ₛ F₁₀ F₁ hF₁ηA hF₁ₛ hF₁₀ hFJ₁ₛ m₁R hDisj hComplement
      hPicard₁ x₁ sigma hpSigma E₁ₛ j₁s rfl hClose₁.symm t₁ t₁η t₁ₛ
  let α₁c := (ContinuousMonoidHom.ofClass (continuousConjAut t₁)).comp
    (fundamentalGroupHom a₁η x₁)
  let fRaw₁ : TopologicalAbelianization (π₁ᵉᵗ(x₁)) →ₜ* AB₁ :=
    TopologicalAbelianization.lift (r₁.comp α₁c)
  let sOrig₁ := sp₁.comp (ContinuousMonoidHom.ofClass Mη₁.symm)
  let fOrig₁ := fRaw₁.comp (ContinuousMonoidHom.ofClass Aη₁.symm)
  obtain ⟨hOrigSurj₁, hOrigFin₁, hOrigAbSurj₁, _, hOrigKer₁, hOrigAbSq₁⟩ :=
    originalMixedSpecialization_transport sigma p Mη₁ Aη₁ hAbComp₁ sp₁ fRaw₁
      hsp₁ hFin₁ hRawSurj₁ hRawProP₁ hRawKer₁ hRawAb₁
  obtain ⟨cₚ₁, hCriterion₁⟩ := hPrimary₁ Aη₁
    (fun a => hGalois₁ (μL a) (μO a) (hInertiaO a)) t₁ r₁ rp₁ hr₁ hp₁
  let FOrig₁ := coefficientBaseChangeIso k K f σO
  let q₁Native := tameProjection dZ₁ j₁s y₁
  let g₁Native := (tameProjection c₁ₛ i₁ₛ (yₛ₁ ≫ qₛ₁)).comp
    ((fundamentalGroupHom qₛ₁ yₛ₁).comp (fundamentalGroupHom J₁ₛ.hom y₁))
  obtain ⟨tOrig₁, _, ⟨aOrig₁, haOrig₁, hAAct₁⟩, bOrig₁, hbOrig₁, hBAct₁⟩ :=
    exists_paired_originalFrobeniusLifts
      k K f markX σO sigma x₁ F₁η t₁η
      (G := π₁ᵗ(dZ₁, j₁s, y₁)) (H := π₁ᵉᵗ(y₁))
      (P := π₁ᵗ(c₁ₛ, i₁ₛ, yₛ₁ ≫ qₛ₁)) (Γ := Gal(κ/kₛ))
      πₛ₁ q₁Native g₁Native sp₁ φ⁻¹ Mη₁ native₁
      (hMixedAct₁ F₁η.hom FOrig₁.hom hP₀Frob₁ t₁η)
  let dOrig₁ := FullOuterEquiv.schemeIsoGroupEquiv x x FOrig₁
    (pullbackFiberIso FOrig₁.hom x ≪≫ tOrig₁)
  have hCenter₁ := completedClosedMixedCenter_of_hyperbolic MC₁ jC₁ p sigma hpSigma
    hPrimeSigma hType₁ y₁
  let comparison : Result :=
    ⟨cₚ₁, sOrig₁, fOrig₁, hOrigSurj₁, hOrigFin₁, hOrigAbSq₁, hOrigKer₁, hCriterion₁,
      native₁.geometricEquiv, hCenter₁, aOrig₁, haOrig₁, bOrig₁, hbOrig₁,
      (MixedAbelianProSigma.congr sigma dOrig₁).toMulEquiv, hAAct₁, hBAct₁⟩
  have hCartesianEta : IsPullback w₁η a₁η bRL q₁R :=
    (IsPullback.of_hasPullback bRL q₁R).of_iso' J₁η (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (hJ₁ηCoeff.trans (Category.comp_id _).symm) (hJ₁η.trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  let S : OriginalCompletedCurveProjectionSquares (I₁.supportComplement.ι ≫ c₁A)
      bR (Spec.algebraMap F K) (Spec.algebraMap K L) bRL s r β gXF u₁ pXF
      (pullback.snd b f) (pullback.fst b f) q₁R w₁η a₁η (i₁ₛ ≫ c₁ₛ) J₁ₛ :=
    ⟨a₁R, hQ₁, hCartesianEta, P₁, hP₁, hP₁Orig, P₀₁, hP₀₁, hP₀Snd₁, hJ₁ₛCoeff, hJ₁ₛOrig⟩
  obtain ⟨d, hRep, hClosedAbelian⟩ :=
    exists_residueTameAndAbelianMaps_of_completedOpenIso J₁ₛ b₁s y₁ πₛ₁
      q₁Native native₁.geometricEquiv (fundamentalGroupHom qₛ₁ yₛ₁)
      (tameProjection c₁ₛ i₁ₛ (yₛ₁ ≫ qₛ₁)) native₁.geometricEquiv_apply r₁ hr₁
  let : ConnectedSpace (pullback bRL q₁R : Scheme) :=
    J₁η.hom.homeomorph.connectedSpace_iff.mp inferInstance
  have hPrimeTo := abelianProSigmaMap_completeDVR_closed_surjective
    R p c₁R B₁ Q₁ rfl (x₁ ≫ J₁η.hom) y₁ (Set.singleton p)ᶜ
    (fun h => h (Set.mem_singleton p))
  refine ⟨S, tOrig₁, comparison, hOrigAbSurj₁, rfl, ⟨?_⟩⟩
  exact ⟨t₁, tProj₁, r₁, d, hRep, hClosedAbelian, Aη₁, hAbMap₁, hRawSurj₁, hRawProP₁,
    hPrimeTo, rfl⟩

end

section

variable {A E L kₛ : Type} [CommRing A] [IsLocalRing A] [Field E] [Field L] [Field kₛ]
  (R : ValuationSubring E) [Algebra E L] [Algebra R L] [IsScalarTower R E L]
  [Algebra kₛ (ResidueField R)] [IsAlgClosure kₛ (ResidueField R)]
  [IsSepClosure kₛ (ResidueField R)]
  [IsSepClosure E L] [IsAlgClosed L]
  (i : A →+* R) (e : ResidueField A ≃+* kₛ)
  {C : Scheme} (c : C ⟶ Spec (.of A)) (I : C.IdealSheafData)

local notation "d₀" => Spec.map (CommRingCat.ofHom i)
local notation "s" => Spec.map (CommRingCat.ofHom (e.toRingHom.comp (residue A)))
local notation "r" => Spec.map (CommRingCat.ofHom (residue R))
local notation "β" => Spec.algebraMap kₛ (ResidueField R)
local notation "Cᵣ" => (pullback c d₀ : Scheme)
local notation "cᵣ" => pullback.snd c d₀
local notation "Q" => Scheme.IdealSheafData.supportComplement (I.comap (pullback.fst c d₀))
local notation "O" => ((Scheme.Opens.ι Q) ≫ cᵣ)
local notation "Cₛ" => (pullback s c : Scheme)
local notation "cₛ" => pullback.fst s c
local notation "Uₛ" => (pullback s (I.supportComplement.ι ≫ c) : Scheme)
local notation "iₛ" => coefficientModelMap s c I.supportComplement.ι
local notation "Z" => (pullback cₛ β : Scheme)
local notation "V" => (pullback r O : Scheme)
local notation "bRE" => Spec.algebraMap R E
local notation "bEL" => Spec.algebraMap E L
local notation "bRL" => Spec.algebraMap R L
local notation "Uη" => (pullback O bRE : Scheme)
local notation "iη" => (Iso.hom (pullbackSymmetry O bRE) ≫
  coefficientModelMap bRE cᵣ (Scheme.Opens.ι Q) ≫ Iso.hom (pullbackSymmetry bRE cᵣ))
local notation "gη" => iη ≫ pullback.snd cᵣ bRE
local notation "Wη" => (pullback bEL gη : Scheme)
local notation "jₛ" => coefficientModelMap β cₛ iₛ ≫ Iso.hom (pullbackSymmetry β cₛ)

/-- The arithmetic and geometric comparison for fixed marked closed and
generic fibres, with the full abelian map and the original Frobenius path. -/
@[expose] noncomputable def originalCompletedPointedFrobeniusAt
    (J : V ≅ pullback β (iₛ ≫ cₛ))
    (G : CompletedMarkedClosedGeometry R i e c I (J.hom ≫ jₛ))
    (H : CompletedMarkedGenericGeometry (L := L) R i c I)
    (hDim : SmoothOfRelativeDimension 1 cᵣ)
    (hRL : bRL = bEL ≫ bRE)
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
    (p : ℕ) [Fact p.Prime] (sigma : Set ℕ) {T : Type} [Monoid T]
    (μ : T →* Gal(K/k)) (σ : Gal(K/k)) (φ : Gal(ResidueField R/kₛ)) : Prop := by
  let : SmoothOfRelativeDimension 1 cᵣ := hDim
  let : IsIntegral Cₛ := G.integralClosed
  let : IsProper cₛ := G.properClosed
  let : SmoothOfRelativeDimension 1 cₛ := G.smoothClosed
  let : GeometricallyIntegral cₛ := G.geomIntegralClosed
  let : IsOpenImmersion iₛ := G.openClosed
  let : IsIntegral Uₛ := G.integralOpenClosed
  let : CompactSpace Uₛ := G.compactOpenClosed
  let : QuasiSeparatedSpace Uₛ := G.separatedOpenClosed
  let : IsIntegral Z := G.integralGeometricClosed
  let : IsIntegral V := G.integralGeometricOpenClosed
  let dZ := pullback.snd cₛ β
  let : SmoothOfRelativeDimension 1 dZ := G.smoothGeometricClosed
  let j : V ⟶ Z := J.hom ≫ jₛ
  let : IsOpenImmersion j := G.openGeometricClosed
  let y := Scheme.genericExtensionMorphism V (SeparableClosure (Scheme.functionField V))
  let bₛ := pullback.snd β (iₛ ≫ cₛ)
  let πₛ := tameArithmeticProjection kₛ (ResidueField R) cₛ iₛ ((y ≫ J.hom) ≫ bₛ)
  let : IsIntegral (pullback cᵣ bRL : Scheme) := H.integralGeometricGeneric
  let : IsOpenImmersion iη := H.openGeneric
  let : IsIntegral Uη := H.integralOpenGeneric
  let : IsIntegral Wη := H.integralGeometricOpenGeneric
  let m := tameGenericMarking E L gη
  let Λ := SeparableClosure (Scheme.functionField Uη)
  let : Algebra (Scheme.functionField Wη) Λ := m.fieldAlgebra
  let z := Scheme.genericExtensionMorphism Wη Λ
  let jGeneric := descendedOpenEtaInclusion cᵣ bRE bRL hRL iη
  let : IsOpenImmersion jGeneric := descendedOpen_isOpenImmersion cᵣ bRE bRL hRL iη
  let : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵗ(dZ, j, y)) :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator π₁ᵗ(dZ, j, y))
      (Subgroup.isClosed_closedCommutator π₁ᵗ(dZ, j, y))
  let B := coefficientBaseChangeIso k K f σ
  exact ∃ (t : fiber (x ≫ B.hom) ≅ fiber x)
      (D : OriginalCompletedFrobeniusComparison k K f x p sigma μ πₛ σ⁻¹ φ⁻¹
        (T := π₁ᵗ(pullback.snd cᵣ bRL, jGeneric, z)) (U := π₁ᵗ(dZ, j, y))),
      Function.Surjective D.specializeAbelian ∧
        D.action = (MixedAbelianProSigma.congr sigma
          (FullOuterEquiv.schemeIsoGroupEquiv x x B
            (pullbackFiberIso B.hom x ≪≫ t))).toMulEquiv

/-- Existence of the comparison at the chosen completed marked model. -/
@[expose] noncomputable def originalCompletedPointedFrobeniusExists
    {M : Type} (m : M → (Spec (.of A) ⟶ C)) (hm : ∀ a, m a ≫ c = 𝟙 _)
    (hRL : bRL = bEL ≫ bRE)
    (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X : Scheme} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
    (p : ℕ) [Fact p.Prime] (sigma : Set ℕ) {T : Type} [Monoid T]
    (μ : T →* Gal(K/k)) (σ : Gal(K/k)) (φ : Gal(ResidueField R/kₛ)) : Prop :=
  ∃ (J : V ≅ pullback β (iₛ ≫ cₛ))
    (gR : CompletedMarkedRelativeGeometry R i c I m hm)
    (gC : CompletedMarkedClosedGeometry R i e c I (J.hom ≫ jₛ))
    (gG : CompletedMarkedGenericGeometry (L := L) R i c I),
    originalCompletedPointedFrobeniusAt R i e c I J gC gG gR.smoothR hRL k K f x p sigma μ σ φ

end

section

variable {k K F A kₛ : Type} [Field k] [Field K] [Field F] [Field kₛ]
  [CommRing A] [IsLocalRing A] [Algebra A F]
  [Algebra k K] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
  [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
  (eₛ : ResidueField A ≃+* kₛ)

variable {X CX XF C₁A : Scheme}
  [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
  (cX : CX ⟶ Spec (.of k)) [IsProper cX] [SmoothOfRelativeDimension 1 cX]
  [GeometricallyIntegral cX] (jX : X ⟶ CX) [IsOpenImmersion jX]
  [IsIntegral (pullback (Spec.algebraMap k K) (jX ≫ cX) : Scheme)]
  (markX : TameGenericMarking k K (jX ≫ cX))
  (gXF : XF ⟶ Spec (.of F)) (pXF : XF ⟶ X)
  (hFX : IsPullback gXF pXF (Spec.algebraMap k F) (jX ≫ cX))
  (c₁A : C₁A ⟶ Spec (.of A)) [IsProper c₁A]
  [SmoothOfRelativeDimension 1 c₁A] [GeometricallyConnected c₁A]
  (I₁ : C₁A.IdealSheafData) [IsFiniteEtale (I₁.subschemeι ≫ c₁A)]
  (u₁ : XF ⟶ (I₁.supportComplement : Scheme))
  (hCart₁ : IsPullback gXF u₁ (Spec.algebraMap A F) (I₁.supportComplement.ι ≫ c₁A))

include hFX hCart₁
/-- The original mixed and abelian specialization over the chosen completed
valuation has the actual primary kernel and the two original Frobenius lifts. -/
theorem exists_oneCurveFrobenius
    {ι₁ : Type} [Finite ι₁] (hThree₁ : 3 ≤ Nat.card ι₁)
    (n₁A : ι₁ → (Spec (.of A) ⟶ C₁A))
    (hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _)
    (hInj₁ : ∀ z : Spec (.of A), Function.Injective (fun j => n₁A j z))
    (hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (p ℓ : ℕ) [Fact p.Prime] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    {E L : Type} [Field E] [Field L] [Algebra F E] [Algebra E L]
    [CharZero E] [CharZero L] [IsAlgClosed L] [IsSepClosure E L] [Algebra K L]
    (R : ValuationSubring E) [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharZero R] [IsFractionRing R E]
    [Algebra R L] [IsScalarTower R E L]
    [Fintype kₛ] [CharP kₛ p] [Algebra kₛ (IsLocalRing.ResidueField R)]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    [CharP (IsLocalRing.ResidueField R) p] [IsSepClosure kₛ (IsLocalRing.ResidueField R)]
    [IsAlgClosure kₛ (IsLocalRing.ResidueField R)]
    (i : A →+* R) [IsLocalHom i] (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (hRes : (algebraMap kₛ (IsLocalRing.ResidueField R)).comp (eₛ).toRingHom =
      IsLocalRing.ResidueField.map i)
    (hFrob :
      (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ (ResidueField R)).toRingEquiv =
        ResidueField.mapEquiv t)
    (hFixA : t.toRingHom.comp i = i)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    (σF : Gal(K/F))
    (hσF : α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σF.toRingHom)
    (hFieldK : (algebraMap E L).comp (algebraMap F E) =
      (algebraMap K L).comp (algebraMap F K))
    (hGenericK : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A F)
    (hRL : Spec.algebraMap R L = Spec.algebraMap E L ≫ Spec.algebraMap R E)
    {J : Type} [Monoid J] (μO : J →* Gal(K/k))
    (inertia : J ≃* Gal(L/E))
    (hInertiaO : ∀ a z, inertia a (algebraMap K L z) = algebraMap K L (μO a z))
    (Vη : ValuationSubring L)
    [Algebra R Vη] [IsScalarTower R Vη L] [IsLocalHom (algebraMap R Vη)]
    [Algebra R (IsLocalRing.ResidueField Vη)] [IsScalarTower R Vη (IsLocalRing.ResidueField Vη)]
    [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    (hValuationInertia : Function.Surjective ((Vη.decompositionSubgroup E).subtype.comp
      (Vη.inertiaSubgroup E).subtype)) :
    let f := jX ≫ cX
    let b := Spec.algebraMap k K
    let Xbar := pullback b f
    let ΩX := SeparableClosure X.functionField
    have hIrrX : IrreducibleSpace Xbar :=
      @irreducibleSpace_of_isIntegral Xbar (originalGeometricOpen_isIntegral k K cX jX)
    let _ : Algebra Xbar.functionField ΩX := markX.fieldAlgebra
    let x := Xbar.genericExtensionMorphism ΩX
    let sigma : Set ℕ := {ℓ}
    let κ := IsLocalRing.ResidueField R
    let φ : Gal(κ/kₛ) := FiniteField.frobeniusAlgEquivOfAlgebraic kₛ κ
    let σO := σF.restrictScalars k
    have _ : ConnectedSpace Xbar := @IrreducibleSpace.connectedSpace Xbar _ hIrrX
    originalCompletedPointedFrobeniusExists (A := A) (L := L)
      R i eₛ c₁A I₁ n₁A hn₁A hRL
      k K f x p sigma μO σO φ := by
  intro f b Xbar ΩX hIrrX hΩX x sigma κ φ σO hConnX
  have expanded := exists_oneCurveFrobeniusWithOpen
    (k := k) (K := K) (F := F) (A := A) eₛ cX jX markX gXF pXF hFX c₁A I₁ u₁ hCart₁
    (lt_of_lt_of_le (show 2 < Nat.card ι₁ from hThree₁) (Nat.le_add_left _ _))
    n₁A hn₁A hInj₁ hI₁ p ℓ hℓ hℓp (E := E) (L := L) R i t τ α hRes hFrob hFixA hτ
    hα σF hσF hFieldK hGenericK hRL μO inertia hInertiaO Vη hValuationInertia
  obtain ⟨J, relative, closed, generic, _, path, comparison, surjective, action, _⟩ := expanded
  exact ⟨J, relative, closed, generic, path, comparison, surjective, action⟩

end

end AnabelianGeometry.WeightFiltration
