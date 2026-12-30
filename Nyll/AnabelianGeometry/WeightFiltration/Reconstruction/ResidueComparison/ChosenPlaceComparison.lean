/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedOriginalPlaceScalars
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalCompletedPointedFrobenius
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.CompletedPrimeResidueLiftComposition
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.ResidueComparison.ChosenPlaceResidueBoundary
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.OriginalSpecializationModPowerAction
public import Nyll.AnabelianGeometry.WeightFiltration.Reconstruction.MarkedParameterCharts.NativeParameterLiftAtOriginalPlace
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality

/-! # The actual paired specialization at a degree-one place -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame IsLocalRing NumberField IsDedekindDomain
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open AnabelianGeometry.ArithmeticIsomorphisms
open ClassFieldTower.Martinet.Shafarevich ValuationTheory ValuationTheory.DiscreteValuationField
open RamificationTheory.HilbertRamification.ValuationSubring
open scoped NumberField

namespace AnabelianGeometry.WeightFiltration

/-- The normality and connectedness needed for the prime-field comparison
hold for the actual smooth proper fibre and its given open immersion. -/
private theorem originalResidueOpen_geometry_for_primeFieldGC
    {k : Type} [Field k] {C U : Scheme} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (j : U ⟶ C) [IsOpenImmersion j] :
    IsNormalIntegral C ∧ IsNormalIntegral U ∧ IsLocallyNoetherian U ∧
      GeometricallyConnected c ∧ GeometricallyConnected (j ≫ c) := by
  let : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  let : Smooth (j ≫ c) := inferInstance
  let : Surjective (j ≫ c) :=
    ⟨fun z => ⟨Nonempty.some inferInstance, Subsingleton.elim _ z⟩⟩
  let : GeometricallyIntegral (j ≫ c) :=
    GeometricallyIntegral.comp_of_isOpenImmersion j c
  exact ⟨Smooth.isNormalIntegral_of_isIntegral c,
    Smooth.isNormalIntegral_of_isIntegral (j ≫ c),
    LocallyOfFiniteType.isLocallyNoetherian (j ≫ c),
    GeometricallyIrreducible.geometricallyConnected c,
    GeometricallyIrreducible.geometricallyConnected (j ≫ c)⟩

section

variable {k K F kₛ : Type} [Field k] [Field K] [Field F] [Field kₛ]
  [Algebra k K] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
  [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
  (A₀ : ValuationSubring F) (eₛ : ResidueField A₀ ≃+* kₛ)

variable {X Y CX CY XF YF C₁A C₂A : Scheme}
  [IsIntegral X] [IsIntegral Y] [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (cX : CX ⟶ Spec (.of k)) (cY : CY ⟶ Spec (.of k))
  [IsProper cX] [IsProper cY] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY] [GeometricallyIntegral cX] [GeometricallyIntegral cY]
  (jX : X ⟶ CX) (jY : Y ⟶ CY) [IsOpenImmersion jX] [IsOpenImmersion jY]

variable [hIntX : IsIntegral (pullback (Spec.algebraMap k K) (jX ≫ cX) : Scheme)]
  [hIntY : IsIntegral (pullback (Spec.algebraMap k K) (jY ≫ cY) : Scheme)]
  (markX : TameGenericMarking k K (jX ≫ cX)) (markY : TameGenericMarking k K (jY ≫ cY))
  (gXF : XF ⟶ Spec (.of F)) (gYF : YF ⟶ Spec (.of F))
  (pXF : XF ⟶ X) (pYF : YF ⟶ Y)
  (hFX : IsPullback gXF pXF (Spec.algebraMap k F) (jX ≫ cX))
  (hFY : IsPullback gYF pYF (Spec.algebraMap k F) (jY ≫ cY))
  (c₁A : C₁A ⟶ Spec (.of A₀))
  (c₂A : C₂A ⟶ Spec (.of A₀))
  [IsProper c₁A] [SmoothOfRelativeDimension 1 c₁A] [GeometricallyConnected c₁A]
  [IsProper c₂A] [SmoothOfRelativeDimension 1 c₂A] [GeometricallyConnected c₂A]
  (I₁ : C₁A.IdealSheafData) (I₂ : C₂A.IdealSheafData)
  [IsFiniteEtale (I₁.subschemeι ≫ c₁A)] [IsFiniteEtale (I₂.subschemeι ≫ c₂A)]
  (u₁ : XF ⟶ (I₁.supportComplement : Scheme)) (u₂ : YF ⟶ (I₂.supportComplement : Scheme))
  (hCart₁ : IsPullback gXF u₁
    (Spec.algebraMap A₀ F)
    (I₁.supportComplement.ι ≫ c₁A))
  (hCart₂ : IsPullback gYF u₂
    (Spec.algebraMap A₀ F)
    (I₂.supportComplement.ι ≫ c₂A))

section

variable
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (hHyper₁ : 2 < 2 * SmoothProperCurve.geometricGenus k cX + Nat.card ι₁)
    (hHyper₂ : 2 < 2 * SmoothProperCurve.geometricGenus k cY + Nat.card ι₂)
    (hExc : (SmoothProperCurve.geometricGenus k cX, Nat.card ι₁) ≠ (1, 1))
    (n₁A : ι₁ → (Spec (.of A₀) ⟶ C₁A)) (n₂A : ι₂ → (Spec (.of A₀) ⟶ C₂A))
    (hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _) (hn₂A : ∀ j, n₂A j ≫ c₂A = 𝟙 _)
    (hInj₁ : ∀ z : Spec (.of A₀), Function.Injective (fun j => n₁A j z))
    (hInj₂ : ∀ z : Spec (.of A₀), Function.Injective (fun j => n₂A j z))
    (hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (hI₂ : (I₂.support : Set C₂A) = ⋃ j, Set.range (n₂A j))
    (p ℓ N : ℕ) [Fact p.Prime] (hℓ : ℓ.Prime)
    (hcard : Nat.card kₛ = p) (hℓp : ℓ ≠ p) (hpN : ¬ p ∣ N)

variable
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
    (i : A₀ →+* R) [IsLocalHom i] (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (hRes : (algebraMap kₛ (IsLocalRing.ResidueField R)).comp (eₛ).toRingHom =
      IsLocalRing.ResidueField.map i)
    (hFrob : (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ (ResidueField R)).toRingEquiv =
      ResidueField.mapEquiv t)
    (hFixA : t.toRingHom.comp i = i)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    (σF : Gal(K/F))
    (hσF : α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σF.toRingHom)
    (hFieldK : (algebraMap E L).comp (algebraMap F E) =
      (algebraMap K L).comp (algebraMap F K))
    (hGenericK : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A₀ F)
    (hRL : Spec.algebraMap R L = Spec.algebraMap E L ≫ Spec.algebraMap R E)

variable
    {J : Type} [Monoid J] (μO : J →* Gal(K/k))
    (μL : J ≃* Gal(L/E))
    (hInertiaO : ∀ a z, μL a (algebraMap K L z) = algebraMap K L (μO a z))
    (Vη : ValuationSubring L)
    [Algebra R Vη] [IsScalarTower R Vη L] [IsLocalHom (algebraMap R Vη)]
    [Algebra R (IsLocalRing.ResidueField Vη)] [IsScalarTower R Vη (IsLocalRing.ResidueField Vη)]
    [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    (hValuationInertia : Function.Surjective ((Vη.decompositionSubgroup E).subtype.comp
      (Vη.inertiaSubgroup E).subtype))

include hFX hFY hCart₁ hCart₂ hHyper₁ hHyper₂ hExc hn₁A hn₂A hInj₁ hInj₂ hI₁ hI₂ hℓ
  hcard hℓp hpN hRes hFrob hFixA hτ hα hσF hFieldK hGenericK hRL hInertiaO hValuationInertia

/-- At the selected split place, specialize the original mixed map. The lift of
the resulting marked residue isomorphism over this very valuation ring
compares with the original geometric action modulo the chosen exponent. -/
theorem exists_primeField_geometricIso_modPower_of_completedScalars_of_hyperbolic :
    let f := jX ≫ cX
    let g := jY ≫ cY
    let A := A₀
    let s := Spec.map (CommRingCat.ofHom ((eₛ).toRingHom.comp (residue A)))
    MarkedResidueOpenIsomorphismsLift s c₁A c₂A
      I₁.supportComplement.ι I₂.supportComplement.ι →
    let b := Spec.algebraMap k K
    let Xbar := pullback b f
    let Ybar := pullback b g
    let ΩX := SeparableClosure X.functionField
    let ΩY := SeparableClosure Y.functionField
    let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntX
    let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntY
    let _ : Algebra Xbar.functionField ΩX := markX.fieldAlgebra
    let _ : Algebra Ybar.functionField ΩY := markY.fieldAlgebra
    let x := Xbar.genericExtensionMorphism ΩX
    let y := Ybar.genericExtensionMorphism ΩY
    let πX := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let πY := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    let sigma : Set ℕ := {ℓ}
    ∀ (Φ : ArithmeticQuotient sigma πX.ker ≃ₜ* ArithmeticQuotient sigma πY.ker)
      (hΦ : ∀ z, arithmeticProjection sigma πY (Φ z) = arithmeticProjection sigma πX z),
    ∀ [Finite (abelianModPower (Aut (fiber y)) N)],
    (∀ σ : Gal(K/F), ∀ z : TopologicalAbelianization (Aut (fiber y)),
      let q := QuotientGroup.mk' (powMonoidHom N).range
      q (geometricAbelianGaloisAction k K Y g y (σ.restrictScalars k) z) = q z) →
      let bF := Spec.algebraMap k F
      ∃ (I : pullback bF f ≅ pullback bF g)
        (hI : I.hom ≫ pullback.fst bF g = pullback.fst bF f),
        let B := constantCoverIsoScalarExtension k F K f g I hI
        ∃ t : fiber (x ≫ B.hom) ≅ fiber y, ∀ z,
          let P := QuotientGroup.mk'
            (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) N).range
          P (geometricAbelianMap x y B.hom t z) =
            P (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z) := by
  intro f g A s hLift b Xbar Ybar ΩX ΩY hIrrX hIrrY hΩX hΩY x y πX πY sigma Φ hΦ hFin hTrivial bF
  let i₁ₛ := coefficientModelMap s c₁A I₁.supportComplement.ι
  let i₂ₛ := coefficientModelMap s c₂A I₂.supportComplement.ι
  let c₁ₛ := pullback.fst s c₁A
  let c₂ₛ := pullback.fst s c₂A
  let e := eₛ
  let κ := ResidueField R
  let bR := Spec.map (CommRingCat.ofHom i)
  let β := Spec.algebraMap kₛ κ
  let r := Spec.map (CommRingCat.ofHom (residue R))
  let bRE := Spec.algebraMap R E
  let bEL := Spec.algebraMap E L
  let bRL := Spec.algebraMap R L
  let σO := σF.restrictScalars k
  let : ConnectedSpace Xbar := inferInstance
  let : ConnectedSpace Ybar := inferInstance
  have hOne₁ := exists_oneCurveFrobeniusWithOpen
    (k := k) (K := K) (F := F) (A := A) e cX jX markX
    gXF pXF hFX c₁A I₁ u₁ hCart₁
    hHyper₁
    n₁A hn₁A hInj₁ hI₁ p ℓ hℓ hℓp (E := E) (L := L) R i t τ α
    hRes hFrob hFixA hτ
    hα σF hσF hFieldK hGenericK hRL μO μL hInertiaO Vη hValuationInertia
  obtain ⟨J₁ₛ, G₁R, G₁C, G₁G, S₁, hFound₁⟩ := hOne₁
  obtain ⟨tOrig₁, D₁, hAbSurj₁, hAction₁, ⟨M₁⟩⟩ := hFound₁
  let c₁R := pullback.snd c₁A bR
  let B₁ := I₁.comap (pullback.fst c₁A bR)
  let Q₁ := B₁.supportComplement
  let q₁R := Q₁.ι ≫ c₁R
  let cE₁ := pullback.snd c₁R bRE
  let iE₁ := (pullbackSymmetry q₁R bRE).hom ≫ coefficientModelMap bRE c₁R Q₁.ι ≫
    (pullbackSymmetry bRE c₁R).hom
  let U₁ := pullback q₁R bRE
  let W₁η := pullback bEL (iE₁ ≫ cE₁)
  let V₁ₛ := pullback r q₁R
  let Z₁ := pullback c₁ₛ β
  let : SmoothOfRelativeDimension 1 c₁R := G₁R.smoothR
  let : IsOpenImmersion iE₁ := G₁G.openGeneric
  let : IsIntegral U₁ := G₁G.integralOpenGeneric
  let : IsIntegral W₁η := G₁G.integralGeometricOpenGeneric
  let : ConnectedSpace W₁η := inferInstance
  let : IsIntegral (pullback c₁R bRL : Scheme) := G₁G.integralGeometricGeneric
  let m₁ := tameGenericMarking E L (iE₁ ≫ cE₁)
  let Ω₁ := SeparableClosure U₁.functionField
  let : Algebra W₁η.functionField Ω₁ := m₁.fieldAlgebra
  let x₁ := W₁η.genericExtensionMorphism Ω₁
  obtain ⟨proper₁, smooth₁, geom₁, integral₁, openImm₁, intOpen₁, compact₁, sep₁,
    intZ₁, intV₁, _, dimZ₁, _, _, _, openGeom₁, _, _⟩ := G₁C
  let dZ₁ := pullback.snd c₁ₛ β
  let j₁ₛ :=
    J₁ₛ.hom ≫ coefficientModelMap β c₁ₛ i₁ₛ ≫ (pullbackSymmetry β c₁ₛ).hom
  let : SmoothOfRelativeDimension 1 dZ₁ := dimZ₁
  let : IsOpenImmersion j₁ₛ := openGeom₁
  let : ConnectedSpace V₁ₛ := inferInstance
  let : ConnectedSpace (pullback β (i₁ₛ ≫ c₁ₛ) : Scheme) :=
    J₁ₛ.hom.homeomorph.connectedSpace_iff.mp (inferInstance : ConnectedSpace V₁ₛ)
  let y₁ := V₁ₛ.genericExtensionMorphism (SeparableClosure V₁ₛ.functionField)
  let w₁η := pullback.fst bEL (iE₁ ≫ cE₁)
  let a₁η := pullback.snd bEL (iE₁ ≫ cE₁) ≫ pullback.fst q₁R bRE
  let jGeneric₁ := descendedOpenEtaInclusion c₁R bRE bRL hRL iE₁
  let : IsOpenImmersion jGeneric₁ := descendedOpen_isOpenImmersion c₁R bRE bRL hRL iE₁
  let : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵗ(dZ₁, j₁ₛ, y₁)) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵗ(dZ₁, j₁ₛ, y₁))
      (Subgroup.isClosed_closedCommutator π₁ᵗ(dZ₁, j₁ₛ, y₁))
  obtain ⟨hNC₁, hNU₁, hNoethU₁, hConnC₁, hConnU₁⟩ :=
    originalResidueOpen_geometry_for_primeFieldGC c₁ₛ i₁ₛ
  have hOne₂ := exists_oneCurveFrobeniusWithOpen
    (k := k) (K := K) (F := F) (A := A) e cY jY markY
    gYF pYF hFY c₂A I₂ u₂ hCart₂
    hHyper₂
    n₂A hn₂A hInj₂ hI₂ p ℓ hℓ hℓp (E := E) (L := L) R i t τ α
    hRes hFrob hFixA hτ
    hα σF hσF hFieldK hGenericK hRL μO μL hInertiaO Vη hValuationInertia
  obtain ⟨J₂ₛ, G₂R, G₂C, G₂G, S₂, hFound₂⟩ := hOne₂
  obtain ⟨tOrig₂, D₂, hAbSurj₂, hAction₂, ⟨M₂⟩⟩ := hFound₂
  let c₂R := pullback.snd c₂A bR
  let B₂ := I₂.comap (pullback.fst c₂A bR)
  let Q₂ := B₂.supportComplement
  let q₂R := Q₂.ι ≫ c₂R
  let cE₂ := pullback.snd c₂R bRE
  let iE₂ := (pullbackSymmetry q₂R bRE).hom ≫ coefficientModelMap bRE c₂R Q₂.ι ≫
    (pullbackSymmetry bRE c₂R).hom
  let U₂ := pullback q₂R bRE
  let W₂η := pullback bEL (iE₂ ≫ cE₂)
  let V₂ₛ := pullback r q₂R
  let Z₂ := pullback c₂ₛ β
  let : SmoothOfRelativeDimension 1 c₂R := G₂R.smoothR
  let : IsOpenImmersion iE₂ := G₂G.openGeneric
  let : IsIntegral U₂ := G₂G.integralOpenGeneric
  let : IsIntegral W₂η := G₂G.integralGeometricOpenGeneric
  let : ConnectedSpace W₂η := inferInstance
  let : IsIntegral (pullback c₂R bRL : Scheme) := G₂G.integralGeometricGeneric
  let m₂ := tameGenericMarking E L (iE₂ ≫ cE₂)
  let Ω₂ := SeparableClosure U₂.functionField
  let : Algebra W₂η.functionField Ω₂ := m₂.fieldAlgebra
  let x₂ := W₂η.genericExtensionMorphism Ω₂
  obtain ⟨proper₂, smooth₂, geom₂, integral₂, openImm₂, intOpen₂, compact₂, sep₂,
    intZ₂, intV₂, _, dimZ₂, _, _, _, openGeom₂, _, _⟩ := G₂C
  let dZ₂ := pullback.snd c₂ₛ β
  let j₂ₛ :=
    J₂ₛ.hom ≫ coefficientModelMap β c₂ₛ i₂ₛ ≫ (pullbackSymmetry β c₂ₛ).hom
  let : SmoothOfRelativeDimension 1 dZ₂ := dimZ₂
  let : IsOpenImmersion j₂ₛ := openGeom₂
  let : ConnectedSpace V₂ₛ := inferInstance
  let : ConnectedSpace (pullback β (i₂ₛ ≫ c₂ₛ) : Scheme) :=
    J₂ₛ.hom.homeomorph.connectedSpace_iff.mp (inferInstance : ConnectedSpace V₂ₛ)
  let y₂ := V₂ₛ.genericExtensionMorphism (SeparableClosure V₂ₛ.functionField)
  let w₂η := pullback.fst bEL (iE₂ ≫ cE₂)
  let a₂η := pullback.snd bEL (iE₂ ≫ cE₂) ≫ pullback.fst q₂R bRE
  let jGeneric₂ := descendedOpenEtaInclusion c₂R bRE bRL hRL iE₂
  let : IsOpenImmersion jGeneric₂ := descendedOpen_isOpenImmersion c₂R bRE bRL hRL iE₂
  let : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵗ(dZ₂, j₂ₛ, y₂)) :=
    totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵗ(dZ₂, j₂ₛ, y₂))
      (Subgroup.isClosed_closedCommutator π₁ᵗ(dZ₂, j₂ₛ, y₂))
  obtain ⟨hNC₂, hNU₂, hNoethU₂, hConnC₂, hConnU₂⟩ :=
    originalResidueOpen_geometry_for_primeFieldGC c₂ₛ i₂ₛ
  let BOrig₂ := coefficientBaseChangeIso k K g σO
  let dOrig₂ := FullOuterEquiv.schemeIsoGroupEquiv y y BOrig₂
    (pullbackFiberIso BOrig₂.hom y ≪≫ tOrig₂)
  have hFix := originalFrobenius_abelianPowerAction_trivial_of_splitField
    k F K g markY σF N hTrivial tOrig₂
  have hBoundary := natCard_geometricBoundary_of_originalMarkedFibre
    c₁A I₁ n₁A hn₁A hInj₁ hI₁ s κ
  let : IsProper c₁R := G₁R.properR
  let : GeometricallyIntegral c₁R := G₁R.geomIntegralR
  let : GeometricallyConnected c₁R := G₁R.geomConnectedR
  have hGenus : SmoothProperCurve.geometricGenus k cX =
      SmoothProperCurve.geometricGenus kₛ c₁ₛ :=
    geometricGenus_eq_of_completedOriginalOpen (K := K) (L := L) cX jX gXF pXF hFX
      c₁A I₁.supportComplement.ι u₁ (Spec.algebraMap A₀ F) hCart₁ bR hGenericK s
      (completedDVR_residueSquare_of_residueMap i eₛ hRes)
  have hHyperResidue : 2 < 2 * SmoothProperCurve.geometricGenus kₛ c₁ₛ + Nat.card
      (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ₛ i₁ₛ) := by
    rw [← hGenus, hBoundary]
    exact hHyper₁
  have hExcResidue : (SmoothProperCurve.geometricGenus kₛ c₁ₛ, Nat.card
      (AnabelianGeometry.FiniteField.GeometricBoundaryPoint kₛ κ c₁ₛ i₁ₛ)) ≠ (1, 1) := by
    rw [← hGenus, hBoundary]
    exact hExc
  exact exists_originalGenericIso_of_completedPrimeFieldResidue_of_hyperbolic
    k F K L kₛ κ f g gXF gYF pXF pYF hFX hFY
    c₁A c₂A I₁.supportComplement.ι I₂.supportComplement.ι
    bR (Spec.algebraMap A F) bRL s r u₁ u₂ hCart₁ hCart₂ q₁R q₂R w₁η w₂η a₁η a₂η
    J₁ₛ J₂ₛ x₁ x₂ y₁ y₂ x y S₁ S₂ hLift p N hpN hcard
    sigma ℓ hℓ hℓp (Set.mem_singleton ℓ) hHyperResidue hExcResidue Φ hΦ μO σO⁻¹
    (T₁ := π₁ᵗ(pullback.snd c₁R bRL, jGeneric₁, x₁))
    (T₂ := π₁ᵗ(pullback.snd c₂R bRL, jGeneric₂, x₂))
    (G₁ := π₁ᵗ(dZ₁, j₁ₛ, y₁)) (G₂ := π₁ᵗ(dZ₂, j₂ₛ, y₂))
    dOrig₂ D₁ D₂ M₁ M₂ hAbSurj₂ hAction₂ hFix

end

include hFX hFY hCart₁ hCart₂ in
/-- Specialization for three or more punctures or type (1,2). -/
theorem exists_primeField_geometricIso_modPower_of_completedScalars_of_three_or_type_one_two
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (hChoice : 3 ≤ Nat.card ι₁ ∨ (SmoothProperCurve.geometricGenus k cX, Nat.card ι₁) = (1, 2))
    (hHyper₂ : 2 < 2 * SmoothProperCurve.geometricGenus k cY + Nat.card ι₂)
    (n₁A : ι₁ → (Spec (.of A₀) ⟶ C₁A)) (n₂A : ι₂ → (Spec (.of A₀) ⟶ C₂A))
    (hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _) (hn₂A : ∀ j, n₂A j ≫ c₂A = 𝟙 _)
    (hInj₁ : ∀ z : Spec (.of A₀), Function.Injective (fun j => n₁A j z))
    (hInj₂ : ∀ z : Spec (.of A₀), Function.Injective (fun j => n₂A j z))
    (hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (hI₂ : (I₂.support : Set C₂A) = ⋃ j, Set.range (n₂A j))
    (p ℓ N : ℕ) [Fact p.Prime] (hℓ : ℓ.Prime)
    (hcard : Nat.card kₛ = p) (hℓp : ℓ ≠ p) (hpN : ¬ p ∣ N)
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
    (i : A₀ →+* R) [IsLocalHom i] (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (hRes : (algebraMap kₛ (IsLocalRing.ResidueField R)).comp (eₛ).toRingHom =
      IsLocalRing.ResidueField.map i)
    (hFrob : (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ (ResidueField R)).toRingEquiv =
      ResidueField.mapEquiv t)
    (hFixA : t.toRingHom.comp i = i)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    (σF : Gal(K/F))
    (hσF : α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σF.toRingHom)
    (hFieldK : (algebraMap E L).comp (algebraMap F E) =
      (algebraMap K L).comp (algebraMap F K))
    (hGenericK : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A₀ F)
    (hRL : Spec.algebraMap R L = Spec.algebraMap E L ≫ Spec.algebraMap R E)
    {J : Type} [Monoid J] (μO : J →* Gal(K/k))
    (μL : J ≃* Gal(L/E))
    (hInertiaO : ∀ a z, μL a (algebraMap K L z) = algebraMap K L (μO a z))
    (Vη : ValuationSubring L)
    [Algebra R Vη] [IsScalarTower R Vη L] [IsLocalHom (algebraMap R Vη)]
    [Algebra R (IsLocalRing.ResidueField Vη)] [IsScalarTower R Vη (IsLocalRing.ResidueField Vη)]
    [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    (hValuationInertia : Function.Surjective ((Vη.decompositionSubgroup E).subtype.comp
      (Vη.inertiaSubgroup E).subtype)) :
    type_of% (exists_primeField_geometricIso_modPower_of_completedScalars_of_hyperbolic
      (k := k) (K := K) (F := F) A₀ eₛ cX cY jX jY markX markY
      gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
      (hyperbolic_of_three_or_type_one_two _ _ hChoice) hHyper₂
      (not_one_one_of_three_or_type_one_two _ _ hChoice)
      n₁A n₂A hn₁A hn₂A hInj₁ hInj₂ hI₁ hI₂
      p ℓ N hℓ hcard hℓp hpN (E := E) (L := L) R i t τ α
      hRes hFrob hFixA hτ hα σF hσF hFieldK hGenericK hRL μO μL hInertiaO Vη
      hValuationInertia) :=
  exists_primeField_geometricIso_modPower_of_completedScalars_of_hyperbolic
    (k := k) (K := K) (F := F) A₀ eₛ cX cY jX jY markX markY
    gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
    (hyperbolic_of_three_or_type_one_two _ _ hChoice) hHyper₂
    (not_one_one_of_three_or_type_one_two _ _ hChoice)
    n₁A n₂A hn₁A hn₂A hInj₁ hInj₂ hI₁ hI₂
    p ℓ N hℓ hcard hℓp hpN (E := E) (L := L) R i t τ α
    hRes hFrob hFixA hτ hα σF hσF hFieldK hGenericK hRL μO μL hInertiaO Vη
    hValuationInertia

include hFX hFY hCart₁ hCart₂ in
/-- At the selected split place, specialize the original mixed map. The lift of
the resulting marked residue isomorphism over this very valuation ring
compares with the original geometric action modulo the chosen exponent. -/
theorem exists_primeField_geometricIso_modPower_of_completedScalars
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (hThree₁ : 3 ≤ Nat.card ι₁) (hThree₂ : 3 ≤ Nat.card ι₂)
    (n₁A : ι₁ → (Spec (.of A₀) ⟶ C₁A)) (n₂A : ι₂ → (Spec (.of A₀) ⟶ C₂A))
    (hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _) (hn₂A : ∀ j, n₂A j ≫ c₂A = 𝟙 _)
    (hInj₁ : ∀ z : Spec (.of A₀), Function.Injective (fun j => n₁A j z))
    (hInj₂ : ∀ z : Spec (.of A₀), Function.Injective (fun j => n₂A j z))
    (hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (hI₂ : (I₂.support : Set C₂A) = ⋃ j, Set.range (n₂A j))
    (p ℓ N : ℕ) [Fact p.Prime] (hℓ : ℓ.Prime)
    (hcard : Nat.card kₛ = p) (hℓp : ℓ ≠ p) (hpN : ¬ p ∣ N)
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
    (i : A₀ →+* R) [IsLocalHom i] (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (hRes : (algebraMap kₛ (IsLocalRing.ResidueField R)).comp (eₛ).toRingHom =
      IsLocalRing.ResidueField.map i)
    (hFrob : (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ (ResidueField R)).toRingEquiv =
      ResidueField.mapEquiv t)
    (hFixA : t.toRingHom.comp i = i)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    (σF : Gal(K/F))
    (hσF : α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σF.toRingHom)
    (hFieldK : (algebraMap E L).comp (algebraMap F E) =
      (algebraMap K L).comp (algebraMap F K))
    (hGenericK : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A₀ F)
    (hRL : Spec.algebraMap R L = Spec.algebraMap E L ≫ Spec.algebraMap R E)
    {J : Type} [Monoid J] (μO : J →* Gal(K/k))
    (μL : J ≃* Gal(L/E))
    (hInertiaO : ∀ a z, μL a (algebraMap K L z) = algebraMap K L (μO a z))
    (Vη : ValuationSubring L)
    [Algebra R Vη] [IsScalarTower R Vη L] [IsLocalHom (algebraMap R Vη)]
    [Algebra R (IsLocalRing.ResidueField Vη)] [IsScalarTower R Vη (IsLocalRing.ResidueField Vη)]
    [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    (hValuationInertia : Function.Surjective ((Vη.decompositionSubgroup E).subtype.comp
      (Vη.inertiaSubgroup E).subtype)) :
    type_of% (exists_primeField_geometricIso_modPower_of_completedScalars_of_three_or_type_one_two
      (k := k) (K := K) (F := F) A₀ eₛ cX cY jX jY markX markY
      gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
      (Or.inl hThree₁)
      (lt_of_lt_of_le (show 2 < Nat.card ι₂ from hThree₂) (Nat.le_add_left _ _))
      n₁A n₂A hn₁A hn₂A hInj₁ hInj₂ hI₁ hI₂
      p ℓ N hℓ hcard hℓp hpN (E := E) (L := L) R i t τ α
      hRes hFrob hFixA hτ hα σF hσF hFieldK hGenericK hRL μO μL hInertiaO Vη
      hValuationInertia) :=
  exists_primeField_geometricIso_modPower_of_completedScalars_of_three_or_type_one_two
    (k := k) (K := K) (F := F) A₀ eₛ cX cY jX jY markX markY
    gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
    (Or.inl hThree₁)
    (lt_of_lt_of_le (show 2 < Nat.card ι₂ from hThree₂) (Nat.le_add_left _ _))
    n₁A n₂A hn₁A hn₂A hInj₁ hInj₂ hI₁ hI₂
    p ℓ N hℓ hcard hℓp hpN (E := E) (L := L) R i t τ α
    hRes hFrob hFixA hτ hα σF hσF hFieldK hGenericK hRL μO μL hInertiaO Vη
    hValuationInertia

end

section

variable {k K F : Type} [Field k] [NumberField k] [Field K] [Field F] [NumberField F]
  [Algebra k K] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
  [IsSepClosure k K] [IsAlgClosed K] [CharZero K]
  (v : HeightOneSpectrum (𝓞 F))

local notation "A₀" => (Valuation.valuationSubring (HeightOneSpectrum.valuation F v))
local notation "kₛ" => (decompositionResidueField F (finitePlaceAbsoluteValuationSubring F v))
local notation "eₛ" => (finitePlaceBaseResidueEquivDecompositionResidue F v)

variable {X Y CX CY XF YF C₁A C₂A : Scheme}
  [IsIntegral X] [IsIntegral Y] [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (cX : CX ⟶ Spec (.of k)) (cY : CY ⟶ Spec (.of k))
  [IsProper cX] [IsProper cY] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY] [GeometricallyIntegral cX] [GeometricallyIntegral cY]
  (jX : X ⟶ CX) (jY : Y ⟶ CY) [IsOpenImmersion jX] [IsOpenImmersion jY]

variable [hIntX : IsIntegral (pullback (Spec.algebraMap k K) (jX ≫ cX) : Scheme)]
  [hIntY : IsIntegral (pullback (Spec.algebraMap k K) (jY ≫ cY) : Scheme)]
  (markX : TameGenericMarking k K (jX ≫ cX)) (markY : TameGenericMarking k K (jY ≫ cY))
  (gXF : XF ⟶ Spec (.of F)) (gYF : YF ⟶ Spec (.of F))
  (pXF : XF ⟶ X) (pYF : YF ⟶ Y)
  (hFX : IsPullback gXF pXF (Spec.algebraMap k F) (jX ≫ cX))
  (hFY : IsPullback gYF pYF (Spec.algebraMap k F) (jY ≫ cY))
  (c₁A : C₁A ⟶ Spec (.of (Valuation.valuationSubring (HeightOneSpectrum.valuation F v))))
  (c₂A : C₂A ⟶ Spec (.of (Valuation.valuationSubring (HeightOneSpectrum.valuation F v))))
  [IsProper c₁A] [SmoothOfRelativeDimension 1 c₁A] [GeometricallyConnected c₁A]
  [IsProper c₂A] [SmoothOfRelativeDimension 1 c₂A] [GeometricallyConnected c₂A]
  (I₁ : C₁A.IdealSheafData) (I₂ : C₂A.IdealSheafData)
  [IsFiniteEtale (I₁.subschemeι ≫ c₁A)] [IsFiniteEtale (I₂.subschemeι ≫ c₂A)]
  (u₁ : XF ⟶ (I₁.supportComplement : Scheme)) (u₂ : YF ⟶ (I₂.supportComplement : Scheme))
  (hCart₁ : IsPullback gXF u₁
    (Spec.algebraMap (Valuation.valuationSubring (HeightOneSpectrum.valuation F v)) F)
    (I₁.supportComplement.ι ≫ c₁A))
  (hCart₂ : IsPullback gYF u₂
    (Spec.algebraMap (Valuation.valuationSubring (HeightOneSpectrum.valuation F v)) F)
    (I₂.supportComplement.ι ≫ c₂A))

include hFX hFY hCart₁ hCart₂ in
/-- At the selected split place, specialize the original mixed map. The lift of
the resulting marked residue isomorphism over this very valuation ring
compares with the original geometric action modulo the chosen exponent. -/
theorem exists_chosenPlace_geometricIso_modPower_of_completedScalars
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (hThree₁ : 3 ≤ Nat.card ι₁) (hThree₂ : 3 ≤ Nat.card ι₂)
    (n₁A : ι₁ → (Spec (.of A₀) ⟶ C₁A)) (n₂A : ι₂ → (Spec (.of A₀) ⟶ C₂A))
    (hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _) (hn₂A : ∀ j, n₂A j ≫ c₂A = 𝟙 _)
    (hInj₁ : ∀ z : Spec (.of A₀), Function.Injective (fun j => n₁A j z))
    (hInj₂ : ∀ z : Spec (.of A₀), Function.Injective (fun j => n₂A j z))
    (hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (hI₂ : (I₂.support : Set C₂A) = ⋃ j, Set.range (n₂A j))
    (p ℓ N : ℕ) [Fact p.Prime] (hℓ : ℓ.Prime)
    (hOver : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hDegree : v.asIdeal.inertiaDeg ℤ = 1) (hℓp : ℓ ≠ p) (hpN : ¬ p ∣ N)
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
    (i : A₀ →+* R) [IsLocalHom i] (t : R ≃+* R) (τ : E ≃+* E) (α : L ≃+* L)
    (hRes : (algebraMap kₛ (IsLocalRing.ResidueField R)).comp (eₛ).toRingHom =
      IsLocalRing.ResidueField.map i)
    (hFrob : (FiniteField.frobeniusAlgEquivOfAlgebraic kₛ (ResidueField R)).toRingEquiv =
      ResidueField.mapEquiv t)
    (hFixA : t.toRingHom.comp i = i)
    (hτ : τ.toRingHom.comp (algebraMap R E) = (algebraMap R E).comp t.toRingHom)
    (hα : α.toRingHom.comp (algebraMap E L) = (algebraMap E L).comp τ.toRingHom)
    (σF : Gal(K/F))
    (hσF : α.toRingHom.comp (algebraMap K L) = (algebraMap K L).comp σF.toRingHom)
    (hFieldK : (algebraMap E L).comp (algebraMap F E) =
      (algebraMap K L).comp (algebraMap F K))
    (hGenericK : Spec.algebraMap R L ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.algebraMap K L ≫ Spec.algebraMap F K ≫ Spec.algebraMap A₀ F)
    (hRL : Spec.algebraMap R L = Spec.algebraMap E L ≫ Spec.algebraMap R E)
    {J : Type} [Monoid J] (μO : J →* Gal(K/k))
    (μL : J ≃* Gal(L/E))
    (hInertiaO : ∀ a z, μL a (algebraMap K L z) = algebraMap K L (μO a z))
    (Vη : ValuationSubring L)
    [Algebra R Vη] [IsScalarTower R Vη L] [IsLocalHom (algebraMap R Vη)]
    [Algebra R (IsLocalRing.ResidueField Vη)] [IsScalarTower R Vη (IsLocalRing.ResidueField Vη)]
    [Algebra (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    [IsScalarTower R (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField Vη)]
    (hValuationInertia : Function.Surjective ((Vη.decompositionSubgroup E).subtype.comp
      (Vη.inertiaSubgroup E).subtype)) :
    let f := jX ≫ cX
    let g := jY ≫ cY
    let A := A₀
    let s := Spec.map (CommRingCat.ofHom ((eₛ).toRingHom.comp (residue A)))
    MarkedResidueOpenIsomorphismsLift s c₁A c₂A
      I₁.supportComplement.ι I₂.supportComplement.ι →
    let b := Spec.algebraMap k K
    let Xbar := pullback b f
    let Ybar := pullback b g
    let ΩX := SeparableClosure X.functionField
    let ΩY := SeparableClosure Y.functionField
    let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntX
    let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntY
    let _ : Algebra Xbar.functionField ΩX := markX.fieldAlgebra
    let _ : Algebra Ybar.functionField ΩY := markY.fieldAlgebra
    let x := Xbar.genericExtensionMorphism ΩX
    let y := Ybar.genericExtensionMorphism ΩY
    let πX := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let πY := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    let sigma : Set ℕ := {ℓ}
    ∀ (Φ : ArithmeticQuotient sigma πX.ker ≃ₜ* ArithmeticQuotient sigma πY.ker)
      (hΦ : ∀ z, arithmeticProjection sigma πY (Φ z) = arithmeticProjection sigma πX z),
    ∀ [Finite (abelianModPower (Aut (fiber y)) N)],
    (∀ σ : Gal(K/F), ∀ z : TopologicalAbelianization (Aut (fiber y)),
      let q := QuotientGroup.mk' (powMonoidHom N).range
      q (geometricAbelianGaloisAction k K Y g y (σ.restrictScalars k) z) = q z) →
      let bF := Spec.algebraMap k F
      ∃ (I : pullback bF f ≅ pullback bF g)
        (hI : I.hom ≫ pullback.fst bF g = pullback.fst bF f),
        let B := constantCoverIsoScalarExtension k F K f g I hI
        ∃ t : fiber (x ≫ B.hom) ≅ fiber y, ∀ z,
          let P := QuotientGroup.mk'
            (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) N).range
          P (geometricAbelianMap x y B.hom t z) =
            P (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hcard, _, _⟩ := degreeOnePlace_primeResidue_reconstructionInputs
    F v p hp hOver hDegree kₛ eₛ ℓ hℓ hℓp {ℓ} (Set.mem_singleton ℓ)
  exact exists_primeField_geometricIso_modPower_of_completedScalars
    (k := k) (K := K) (F := F) A₀ eₛ cX cY jX jY markX markY
    gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
    hThree₁ hThree₂ n₁A n₂A hn₁A hn₂A hInj₁ hInj₂ hI₁ hI₂
    p ℓ N hℓ hcard hℓp hpN R i t τ α
    hRes hFrob hFixA hτ hα σF hσF hFieldK hGenericK hRL μO μL hInertiaO Vη
    hValuationInertia

include hFX hFY hCart₁ hCart₂ in
/-- At the selected split place, specialize the original mixed map. The lift of
the resulting marked residue isomorphism over this very valuation ring
compares with the original geometric action modulo the chosen exponent. -/
theorem exists_chosenPlace_geometricIso_modPower
    [FiniteDimensional k F]
    {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂]
    (hThree₁ : 3 ≤ Nat.card ι₁) (hThree₂ : 3 ≤ Nat.card ι₂)
    (n₁A : ι₁ → (Spec (.of A₀) ⟶ C₁A)) (n₂A : ι₂ → (Spec (.of A₀) ⟶ C₂A))
    (hn₁A : ∀ j, n₁A j ≫ c₁A = 𝟙 _) (hn₂A : ∀ j, n₂A j ≫ c₂A = 𝟙 _)
    (hInj₁ : ∀ z : Spec (.of A₀), Function.Injective (fun j => n₁A j z))
    (hInj₂ : ∀ z : Spec (.of A₀), Function.Injective (fun j => n₂A j z))
    (hI₁ : (I₁.support : Set C₁A) = ⋃ j, Set.range (n₁A j))
    (hI₂ : (I₂.support : Set C₂A) = ⋃ j, Set.range (n₂A j))
    (p ℓ N : ℕ) [Fact p.Prime] (hℓ : ℓ.Prime)
    (hOver : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)))
    (hDegree : v.asIdeal.inertiaDeg ℤ = 1) (hℓp : ℓ ≠ p) (hpN : ¬ p ∣ N) :
    let f := jX ≫ cX
    let g := jY ≫ cY
    let A := A₀
    let s := Spec.map (CommRingCat.ofHom ((eₛ).toRingHom.comp (residue A)))
    MarkedResidueOpenIsomorphismsLift s c₁A c₂A
      I₁.supportComplement.ι I₂.supportComplement.ι →
    let b := Spec.algebraMap k K
    let Xbar := pullback b f
    let Ybar := pullback b g
    let ΩX := SeparableClosure X.functionField
    let ΩY := SeparableClosure Y.functionField
    let _ : IrreducibleSpace Xbar := @irreducibleSpace_of_isIntegral Xbar hIntX
    let _ : IrreducibleSpace Ybar := @irreducibleSpace_of_isIntegral Ybar hIntY
    let _ : Algebra Xbar.functionField ΩX := markX.fieldAlgebra
    let _ : Algebra Ybar.functionField ΩY := markY.fieldAlgebra
    let x := Xbar.genericExtensionMorphism ΩX
    let y := Ybar.genericExtensionMorphism ΩY
    let πX := arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd b f)
    let πY := arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd b g)
    let sigma : Set ℕ := {ℓ}
    ∀ (Φ : ArithmeticQuotient sigma πX.ker ≃ₜ* ArithmeticQuotient sigma πY.ker)
      (hΦ : ∀ z, arithmeticProjection sigma πY (Φ z) = arithmeticProjection sigma πX z),
    ∀ [Finite (abelianModPower (Aut (fiber y)) N)],
    (∀ σ : Gal(K/F), ∀ z : TopologicalAbelianization (Aut (fiber y)),
      let q := QuotientGroup.mk' (powMonoidHom N).range
      q (geometricAbelianGaloisAction k K Y g y (σ.restrictScalars k) z) = q z) →
      let bF := Spec.algebraMap k F
      ∃ (I : pullback bF f ≅ pullback bF g)
        (hI : I.hom ≫ pullback.fst bF g = pullback.fst bF f),
        let B := constantCoverIsoScalarExtension k F K f g I hI
        ∃ t : fiber (x ≫ B.hom) ≅ fiber y, ∀ z,
          let P := QuotientGroup.mk'
            (powMonoidHom (α := TopologicalAbelianization (Aut (fiber y))) N).range
          P (geometricAbelianMap x y B.hom t z) =
            P (geometricAbelianEquivOfMixed k K f g x y sigma Φ hΦ z) := by
  intro f g A s hLift b Xbar Ybar ΩX ΩY hIrrX hIrrY hΩX hΩY x y πX πY sigma Φ hΦ hFin hTrivial bF
  let fA := I₁.supportComplement.ι ≫ c₁A
  let gA := I₂.supportComplement.ι ≫ c₂A
  let i₁ₛ := coefficientModelMap s c₁A I₁.supportComplement.ι
  let i₂ₛ := coefficientModelMap s c₂A I₂.supportComplement.ι
  let c₁ₛ := pullback.fst s c₁A
  let c₂ₛ := pullback.fst s c₂A
  let e := eₛ
  obtain ⟨hFinite, hChar, E, hE, FC, i, hLocal, hFE, t, τ,
    hCharE, hkκ, hClosedκ, hCharκ, hSepκ, hAlgκ, hRes, hFrob, hFixA, hτ,
    L, hL, hEL, hAlgL, hSepL, hRAlgebra, hTower, hKL, α, σF, μO, μL,
    hFieldK, hα, hσF, hInertiaO, hGenericK, hRL,
    Vη, hRVη, hRVηL, hVηLocal, hRVηResidue, hTowerVηResidue,
    hκVηResidue, hRκVηResidue, hValuationInertia⟩ :=
    exists_completedOriginalPlaceScalars (k := k) (K := K) v p hOver hDegree
  let : Fintype kₛ := hFinite
  let : CharP kₛ p := hChar
  let : Field E := hE
  let R := FC.valuation.valuationSubring
  let κ := ResidueField R
  let : IsLocalHom i := hLocal
  let : Algebra F E := hFE
  let : CharZero E := hCharE
  let : Algebra kₛ κ := hkκ
  let : IsAlgClosed κ := hClosedκ
  let : CharP κ p := hCharκ
  let : IsSepClosure kₛ κ := hSepκ
  let : IsAlgClosure kₛ κ := hAlgκ
  let : Field L := hL
  let : Algebra E L := hEL
  let : IsAlgClosure E L := hAlgL
  let : IsSepClosure E L := hSepL
  let : IsAlgClosed L := hAlgL.isAlgClosed
  let : Algebra K L := hKL
  let : Algebra R L := hRAlgebra
  let : IsScalarTower R E L := hTower
  let : IsDiscreteValuationRing R := FC.valuationSubring_isDiscreteValuationRing
  let : HenselianLocalRing R := completedPlace_valuationSubring_henselianLocalRing FC
  let : HenselianRing R (IsLocalRing.maximalIdeal R) := FC.henselianRing
  let : IsAdicComplete (IsLocalRing.maximalIdeal R) R := FC.isAdicComplete
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  let : IsFractionRing (↥R) E := FC.toDVF.valuationSubring_isFractionRing
  let : CharZero (↥R) := RingHom.charZero R.subtype
  let : Algebra R Vη := hRVη
  let : IsScalarTower R Vη L := hRVηL
  let : IsLocalHom (algebraMap R Vη) := hVηLocal
  let : Algebra R (ResidueField Vη) := hRVηResidue
  let : IsScalarTower R Vη (ResidueField Vη) := hTowerVηResidue
  let : Algebra κ (ResidueField Vη) := hκVηResidue
  let : IsScalarTower R κ (ResidueField Vη) := hRκVηResidue
  have comparison := exists_chosenPlace_geometricIso_modPower_of_completedScalars
    (k := k) (K := K) (F := F) v cX cY jX jY markX markY
    gXF gYF pXF pYF hFX hFY c₁A c₂A I₁ I₂ u₁ u₂ hCart₁ hCart₂
    hThree₁ hThree₂ n₁A n₂A hn₁A hn₂A hInj₁ hInj₂ hI₁ hI₂
    p ℓ N hℓ hOver hDegree hℓp hpN (E := E) (L := L) R i t τ α
    hRes hFrob hFixA hτ hα σF hσF hFieldK hGenericK hRL μO μL hInertiaO Vη hValuationInertia
  exact comparison hLift Φ hΦ hTrivial

end

end AnabelianGeometry.WeightFiltration
