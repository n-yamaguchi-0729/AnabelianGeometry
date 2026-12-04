/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.AbsolutePrimeContractionOrbit
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseContraction
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.PointedCoverStabilizerPreimage
public import Nyll.EtaleFundamentalGroups.Inertia.RetainedCoverDoubleCosets
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPrimeHeightOne
public import Nyll.EtaleFundamentalGroups.Inertia.HenselianIntegralFiberAction
public import Nyll.EtaleFundamentalGroups.Inertia.PlaceNormalizationInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.GenericPlaceInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteGenericGaloisSurjectivity
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

/-! # Normalization orbits for the geometric boundary of connected covers -/

@[expose] public section

noncomputable section

open AlgebraicCurve IsDedekindDomain
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory SchemeTheory
open AnabelianGeometry.WeightFiltration
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] normalizationCommAlgGaloisAction normalizationInertiaImageAction

/-- Two absolute normalization primes contract to the same prime in the
covering field exactly when the absolute group of that field relates them.
The finite extension can be nonnormal. -/
theorem absoluteNormalizationPrime_contraction_eq_iff_restrictScalars_smul
    (A F L Ω : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field F] [Field L] [Field Ω]
    [Algebra A F] [IsFractionRing A F] [Algebra F L]
    [Algebra A L] [IsScalarTower A F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [Algebra A Ω] [IsScalarTower A F Ω] [IsScalarTower A L Ω]
    [Algebra.IsAlgebraic F Ω] [IsGalois L Ω]
    [IsFractionRing (integralClosure A L) L]
    (Q Q' : Ideal (normalizationCommAlgCat A Ω)) [Q.IsMaximal] [Q'.IsMaximal] :
    absoluteNormalizationPrimeContraction (A := A) (L := L) (Omega := Ω) Q =
        absoluteNormalizationPrimeContraction (A := A) (L := L) (Omega := Ω) Q' ↔
      ∃ σ : Gal(Ω/L), (σ.restrictScalars F) • Q = Q' := by
  let B := integralClosure A L
  let C := integralClosure B Ω
  let : IsIntegrallyClosed B := (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mpr
    (inferInstanceAs (IsIntegrallyClosedIn (integralClosure A L) L))
  let E := normalizationIntegralBaseNativeRingEquiv A B Ω
  let q : Ideal C := Q.comap E.toRingHom
  let q' : Ideal C := Q'.comap E.toRingHom
  let : q.IsMaximal := Ideal.comap_isMaximal_of_surjective _ E.surjective
  let : q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ E.surjective
  let : TopologicalSpace C := ⊥
  let : DiscreteTopology C := ⟨rfl⟩
  let : ContinuousSMul Gal(Ω/L) C := integralClosure_continuousSMul_krull B L Ω
  let : Algebra.IsInvariant B C Gal(Ω/L) := integralClosure_isInvariant_of_isGalois B L Ω
  let : SMulCommClass Gal(Ω/L) B C :=
    ⟨fun σ a b => (galRestrict B L Ω C σ).toLinearEquiv.map_smul a b⟩
  have hq : q.under B = absoluteNormalizationPrimeContraction
      (A := A) (L := L) (Omega := Ω) Q :=
    normalizationIntegralBase_contraction_eq Q
  have hq' : q'.under B = absoluteNormalizationPrimeContraction
      (A := A) (L := L) (Omega := Ω) Q' :=
    normalizationIntegralBase_contraction_eq Q'
  have he (σ : Gal(Ω/L)) : (σ.restrictScalars F) • Q = Q' ↔ σ • q = q' := by
    have h := normalizationIntegralBaseNativeRingEquiv_comap_smul A B Ω F L Q σ
    constructor
    · intro hσ
      exact h.symm.trans (congrArg (Ideal.comap E.toRingHom) hσ)
    · intro hσ
      exact Ideal.comap_injective_of_surjective E.toRingHom E.surjective (h.trans hσ)
  rw [← hq, ← hq']
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
      (A := B) (B := C) (G := Gal(Ω/L)) q q' h
    exact ⟨σ, (he σ).mpr hσ.symm⟩
  · rintro ⟨σ, hσ⟩
    exact (q.under_smul B σ).symm.trans (congrArg (Ideal.under B) ((he σ).mp hσ))

attribute [local instance] Place.instIsFractionRingIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt

/-- The double cosets of the covering subgroup and the geometric
decomposition group parametrize the actual extending primes of a
possibly nonnormal finite cover. -/
theorem exists_connectedNormalizationPrimeDoubleCosetEquiv
    {k F L Ω : Type} [Field k] [Field F] [Field L] [Field Ω]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω]
    [IsSepClosure F Ω] [IsGalois L Ω]
    (v : Place k F) [Algebra v.toValuationSubring Ω]
    [IsScalarTower v.toValuationSubring F Ω] [IsScalarTower v.toValuationSubring L Ω]
    {G : Type*} [Group G] (q : Gal(Ω/F) →* G) (hq : Function.Surjective q) (H : Subgroup G)
    (hH : H.comap q = (AlgEquiv.restrictScalarsHom F : Gal(Ω/L) →* Gal(Ω/F)).range)
    (Q : Ideal (integralClosure v.toValuationSubring Ω)) [Q.IsMaximal] :
    let I := (MulAction.stabilizer Gal(Ω/F) Q).map q
    ∃ e : DoubleCoset.Quotient (H : Set G) (I : Set G) ≃
        HeightOneSpectrum (Place.integralClosureAt L v),
      ∀ σ : Gal(Ω/F), (e (DoubleCoset.mk H I (q σ))).asIdeal =
        absoluteNormalizationPrimeContraction (A := v.toValuationSubring) (L := L) (Omega := Ω)
          (σ • Q) := by
  intro Iimage
  let A := v.toValuationSubring
  let B := Place.integralClosureAt L v
  let I := MulAction.stabilizer Gal(Ω/F) Q
  let R (σ : Gal(Ω/F)) : Ideal (integralClosure A Ω) := σ • Q
  have hR (σ : Gal(Ω/F)) : (R σ).IsMaximal := by
    change (σ • Q).IsMaximal
    let e := MulSemiringAction.toRingAut Gal(Ω/F) (integralClosure A Ω) σ
    exact (Ideal.pointwise_smul_eq_comap (a := σ) Q).symm ▸
      Ideal.comap_isMaximal_of_surjective e.symm.toRingHom e.symm.surjective (K := Q)
  choose P hP using fun σ : Gal(Ω/F) => by
    let : (R σ).IsMaximal := hR σ
    exact exists_heightOneSpectrum_absoluteNormalizationPrimeContraction (L := L) v (R σ)
  have hrel (σ τ : Gal(Ω/F)) :
      DoubleCoset.setoid (H.comap q : Set Gal(Ω/F)) (I : Set Gal(Ω/F)) σ τ ↔ P σ = P τ := by
    rw [DoubleCoset.rel_iff]
    have he : (P σ).asIdeal = (P τ).asIdeal ↔
        ∃ γ : Gal(Ω/L), (γ.restrictScalars F) • R σ = R τ := by
      rw [hP σ, hP τ]
      let : (show Ideal (normalizationCommAlgCat A Ω) from R σ).IsMaximal := hR σ
      let : (show Ideal (normalizationCommAlgCat A Ω) from R τ).IsMaximal := hR τ
      exact absoluteNormalizationPrime_contraction_eq_iff_restrictScalars_smul A F L Ω
        (R σ) (R τ)
    constructor
    · rintro ⟨g, hg, δ, hδ, rfl⟩
      have hg' : g ∈ (AlgEquiv.restrictScalarsHom F : Gal(Ω/L) →* Gal(Ω/F)).range := hH ▸ hg
      obtain ⟨γ, rfl⟩ := hg'
      apply HeightOneSpectrum.ext
      apply he.mpr
      refine ⟨γ, ?_⟩
      change (γ.restrictScalars F) • (σ • Q) = ((γ.restrictScalars F * σ) * δ) • Q
      rw [mul_assoc, mul_smul, mul_smul, (MulAction.mem_stabilizer_iff.mp hδ)]
    · intro h
      obtain ⟨γ, hγ⟩ := he.mp (congrArg HeightOneSpectrum.asIdeal h)
      let g := γ.restrictScalars F
      let δ := (g * σ)⁻¹ * τ
      change g • (σ • Q) = τ • Q at hγ
      refine ⟨g, hH.symm ▸ ⟨γ, rfl⟩, δ, ?_, ?_⟩
      · apply MulAction.mem_stabilizer_iff.mpr
        change ((g * σ)⁻¹ * τ) • Q = Q
        calc
          ((g * σ)⁻¹ * τ) • Q = (g * σ)⁻¹ • (τ • Q) := mul_smul _ _ _
          _ = (g * σ)⁻¹ • ((g * σ) • Q) :=
            congrArg (_ • ·) (hγ.symm.trans (mul_smul _ _ _).symm)
          _ = Q := inv_smul_smul _ _
      · change τ = g * σ * ((g * σ)⁻¹ * τ)
        rw [mul_inv_cancel_left]
  let f : DoubleCoset.Quotient (H.comap q : Set Gal(Ω/F)) (I : Set Gal(Ω/F)) →
      HeightOneSpectrum B := Quotient.lift P (fun σ τ h => (hrel σ τ).mp h)
  have hf : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro σ τ h
      exact Quotient.sound ((hrel σ τ).mpr h)
    · intro w
      obtain ⟨σ, hσ⟩ := exists_smul_absoluteNormalizationPrimeContraction_eq v w Q
      exact ⟨DoubleCoset.mk (H.comap q) I σ, HeightOneSpectrum.ext ((hP σ).trans hσ)⟩
  let e := retainedCoverDoubleCosetEquiv q hq H I
  refine ⟨e.symm.trans (Equiv.ofBijective f hf), ?_⟩
  intro σ
  have he : e (DoubleCoset.mk (H.comap q) I σ) = DoubleCoset.mk H Iimage (q σ) :=
    retainedCoverDoubleCosetEquiv_mk q hq H I σ
  rw [← he]
  change (f (e.symm (e (DoubleCoset.mk (H.comap q) I σ)))).asIdeal = _
  rw [e.symm_apply_apply]
  exact hP σ

attribute [local instance] placeBaseAmbientAlgebra placeBaseAmbientTower

/-- The geometric boundary fibre of the original pointed cover is the
double-coset fibre of its original point stabilizer and cusp inertia. -/
theorem exists_connectedCoverCuspPrimeEquiv
    {κ : Type} [Field κ] [IsAlgClosed κ]
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U] [IsLocallyNoetherian U] [ConnectedSpace U]
    [Algebra κ U.functionField] [IsCurveOver κ U.functionField]
    {Ω : Type} [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    (v : Place κ U.functionField)
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsMaximal]
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L := finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable K L := isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq'
      (RingHom.ext fun a => (j.commutes a).symm)
    let H := MulAction.stabilizer π₁ᵉᵗ(U.genericExtensionMorphism Ω) w
    let I : Subgroup π₁ᵉᵗ(U.genericExtensionMorphism Ω) := genericPlaceInertia U v Q
    let q := absoluteGenericGaloisToFundamentalGroup U Ω
    ∃ E : DoubleCoset.Quotient (H : Set π₁ᵉᵗ(U.genericExtensionMorphism Ω))
        (I : Set π₁ᵉᵗ(U.genericExtensionMorphism Ω)) ≃
        HeightOneSpectrum (Place.integralClosureAt L v),
      ∀ σ : Gal(Ω/K), (E (DoubleCoset.mk H I (q σ))).asIdeal =
        absoluteNormalizationPrimeContraction (A := v.toValuationSubring) (L := L) (Omega := Ω)
          (σ • (show Ideal (integralClosure v.toValuationSubring Ω) from Q)) := by
  intro hInt K L hAlgebra hfinite hsep g j hΩ htower H I q
  let A := v.toValuationSubring
  let : IsSepClosure L Ω :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
  let : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
  let : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Finite κ v.ResidueField := IsCurveOver.finite_residueField v
  let : Algebra.IsIntegral κ v.ResidueField := Algebra.IsIntegral.of_finite κ v.ResidueField
  let : IsSepClosed v.ResidueField :=
    Algebra.IsAlgebraic.isSepClosed (F := κ) (E := v.ResidueField)
  let C := integralClosure A Ω
  let Q₀ : Ideal C := Q
  let : Q₀.IsMaximal := ‹Q.IsMaximal›
  let : SMulCommClass Gal(Ω/K) A C :=
    ⟨fun σ a b => (galRestrict A K Ω C σ).toLinearEquiv.map_smul a b⟩
  let : Q₀.LiesOver (IsLocalRing.maximalIdeal A) :=
    ⟨(IsLocalRing.eq_maximalIdeal (inferInstance : (Q₀.under A).IsMaximal)).symm⟩
  let D := (MulAction.stabilizer Gal(Ω/K) Q₀).map q
  have hI : D = I := by
    change (MulAction.stabilizer Gal(Ω/K) Q₀).map q = I
    rw [← inertia_eq_stabilizer_of_integral_of_residue_isSepClosed A C Gal(Ω/K) Q₀]
    exact (genericPlaceInertia_eq_absoluteInertiaImage U v Q).symm
  let Statement (J : Subgroup π₁ᵉᵗ(U.genericExtensionMorphism Ω)) : Prop :=
    ∃ E : DoubleCoset.Quotient (H : Set π₁ᵉᵗ(U.genericExtensionMorphism Ω)) (J : Set _) ≃
        HeightOneSpectrum (Place.integralClosureAt L v),
      ∀ σ : Gal(Ω/K), (E (DoubleCoset.mk H J (q σ))).asIdeal =
        absoluteNormalizationPrimeContraction (A := A) (L := L) (Omega := Ω) (σ • Q₀)
  have h : Statement D := exists_connectedNormalizationPrimeDoubleCosetEquiv v q
    (absoluteGenericGaloisToFundamentalGroup_surjective U Ω) H
    (pointedCoverStabilizer_comap_absoluteGenericGalois Ω W w) Q₀
  exact (congrArg Statement hI).mp h

end EtaleFundamentalGroups.Inertia
