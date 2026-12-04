/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationPrimeHeightOne
public import Nyll.EtaleFundamentalGroups.Inertia.MarkedNormalizationPlaceFiber
public import Nyll.EtaleFundamentalGroups.GaloisCovers.RetainedFunctionFieldDeck

/-!
# The actual extending places of two pointed marked covers

The two native function-field deck maps are supplied by the original
torsor covers. Their finite quotient comparison uses the given retained
characters. The actual absolute primes determine the respective finite
places, and the induced comparison intertwines their original deck actions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve SchemeTheory
open AlgebraicGeometry.FiniteEtale IsDedekindDomain EtaleFundamentalGroups.Cohomology

namespace EtaleFundamentalGroups.Inertia

attribute [local instance] Place.instIsPrimeCenter Place.instIsFractionRingIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  absolutePlaceNormalizationAction

universe u v

/-- The native deck maps and actual extending places of two pointed covers,
with the correspondence induced by the marked group and its inertia conjugator. -/
abbrev MarkedPointedCoverPlaceFiberCorrespondence
    {U₁ U₂ : Scheme.{u}} [IsIntegral U₁] [IsIntegral U₂]
    [IsNormalIntegral U₁] [IsNormalIntegral U₂]
    [IsLocallyNoetherian U₁] [IsLocallyNoetherian U₂]
    (Ω₁ Ω₂ : Type u) [Field Ω₁] [Field Ω₂]
    [Algebra U₁.functionField Ω₁] [Algebra U₂.functionField Ω₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (W₁ : FiniteEtale U₁) (W₂ : FiniteEtale U₂)
    (A : Type v) [CommGroup A]
    (w₁ : (fiber (U₁.genericExtensionMorphism Ω₁)).obj W₁)
    (w₂ : (fiber (U₂.genericExtensionMorphism Ω₂)).obj W₂)
    {P₁ P₂ : Type*} [Group P₁] [Group P₂]
    (m₁ : π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) →* P₁)
    (m₂ : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) →* P₂)
    (c₁ : π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) → A)
    (c₂ : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) → A)
    (e : P₁ ≃* P₂) (a : A ≃* A)
    {k : Type u} [Field k] [IsAlgClosed k]
    [Algebra k U₁.functionField] [Algebra k U₂.functionField]
    [IsCurveOver k U₁.functionField] [IsCurveOver k U₂.functionField]
    (v₁ : Place k U₁.functionField) (v₂ : Place k U₂.functionField)
    [Algebra v₁.toValuationSubring Ω₁] [Algebra v₂.toValuationSubring Ω₂]
    [IsScalarTower v₁.toValuationSubring U₁.functionField Ω₁]
    [IsScalarTower v₂.toValuationSubring U₂.functionField Ω₂]
    (Q₁ : Ideal (integralClosure v₁.toValuationSubring Ω₁))
    (Q₂ : Ideal (integralClosure v₂.toValuationSubring Ω₂)) (d : P₂) : Prop :=
    ∃ (hW₁ : IsGalois W₁) (hW₂ : IsGalois W₂),
      let : IsGalois W₁ := hW₁
      let : IsIntegral W₁.left := isIntegral_left_of_isConnected_finiteEtale W₁
      let F₁ := U₁.functionField
      let L₁ := W₁.left.functionField
      let : Algebra F₁ L₁ := finiteEtaleFunctionFieldAlgebra W₁
      let : FiniteDimensional F₁ L₁ := finiteDimensional_functionField_of_finiteEtale_isConnected W₁
      let : _root_.IsGalois F₁ L₁ := isGalois_functionField_of_isGalois_finiteEtale W₁ hW₁
      let h₁ : ξ F₁ Ω₁ ≫ U₁.genericExtensionMorphism F₁ = U₁.genericExtensionMorphism Ω₁ := by
        simp only [Scheme.genericExtensionMorphism]
        rw [← Spec.map_comp_assoc]
        congr 1
      let x₁ := (absoluteGenericFiberIso U₁ Ω₁).inv.app W₁ w₁
      let g₁ := genericPointLiftRebase h₁ W₁
        (fiberObjEquivHom (ξ F₁ Ω₁ ≫ U₁.genericExtensionMorphism F₁) W₁ x₁)
      let j₁ := finiteEtaleGenericHomFunctionFieldAlgHom W₁ g₁
      let : Algebra L₁ Ω₁ := j₁.toRingHom.toAlgebra
      let : IsScalarTower F₁ L₁ Ω₁ := by
        apply IsScalarTower.of_algebraMap_eq'
        ext z
        exact (j₁.commutes z).symm
      let : Algebra k L₁ := ((algebraMap F₁ L₁).comp (algebraMap k F₁)).toAlgebra
      let : IsScalarTower k F₁ L₁ := IsScalarTower.of_algebraMap_eq' rfl
      let : IsScalarTower v₁.toValuationSubring L₁ Ω₁ := by
        apply IsScalarTower.of_algebraMap_eq'
        ext t
        change algebraMap v₁.toValuationSubring Ω₁ t = j₁ (algebraMap v₁.toValuationSubring L₁ t)
        calc
          algebraMap v₁.toValuationSubring Ω₁ t =
              algebraMap F₁ Ω₁ (algebraMap v₁.toValuationSubring F₁ t) :=
            IsScalarTower.algebraMap_apply v₁.toValuationSubring F₁ Ω₁ t
          _ = j₁ (algebraMap F₁ L₁ (algebraMap v₁.toValuationSubring F₁ t)) :=
            (j₁.commutes (algebraMap v₁.toValuationSubring F₁ t)).symm
          _ = j₁ (algebraMap v₁.toValuationSubring L₁ t) := by
            rw [IsScalarTower.algebraMap_apply v₁.toValuationSubring F₁ L₁]
      let : IsGalois W₂ := hW₂
      let : IsIntegral W₂.left := isIntegral_left_of_isConnected_finiteEtale W₂
      let F₂ := U₂.functionField
      let L₂ := W₂.left.functionField
      let : Algebra F₂ L₂ := finiteEtaleFunctionFieldAlgebra W₂
      let : FiniteDimensional F₂ L₂ := finiteDimensional_functionField_of_finiteEtale_isConnected W₂
      let : _root_.IsGalois F₂ L₂ := isGalois_functionField_of_isGalois_finiteEtale W₂ hW₂
      let h₂ : ξ F₂ Ω₂ ≫ U₂.genericExtensionMorphism F₂ = U₂.genericExtensionMorphism Ω₂ := by
        simp only [Scheme.genericExtensionMorphism]
        rw [← Spec.map_comp_assoc]
        congr 1
      let x₂ := (absoluteGenericFiberIso U₂ Ω₂).inv.app W₂ w₂
      let g₂ := genericPointLiftRebase h₂ W₂
        (fiberObjEquivHom (ξ F₂ Ω₂ ≫ U₂.genericExtensionMorphism F₂) W₂ x₂)
      let j₂ := finiteEtaleGenericHomFunctionFieldAlgHom W₂ g₂
      let : Algebra L₂ Ω₂ := j₂.toRingHom.toAlgebra
      let : IsScalarTower F₂ L₂ Ω₂ := by
        apply IsScalarTower.of_algebraMap_eq'
        ext z
        exact (j₂.commutes z).symm
      let : Algebra k L₂ := ((algebraMap F₂ L₂).comp (algebraMap k F₂)).toAlgebra
      let : IsScalarTower k F₂ L₂ := IsScalarTower.of_algebraMap_eq' rfl
      let : IsScalarTower v₂.toValuationSubring L₂ Ω₂ := by
        apply IsScalarTower.of_algebraMap_eq'
        ext t
        change algebraMap v₂.toValuationSubring Ω₂ t = j₂ (algebraMap v₂.toValuationSubring L₂ t)
        calc
          algebraMap v₂.toValuationSubring Ω₂ t =
              algebraMap F₂ Ω₂ (algebraMap v₂.toValuationSubring F₂ t) :=
            IsScalarTower.algebraMap_apply v₂.toValuationSubring F₂ Ω₂ t
          _ = j₂ (algebraMap F₂ L₂ (algebraMap v₂.toValuationSubring F₂ t)) :=
            (j₂.commutes (algebraMap v₂.toValuationSubring F₂ t)).symm
          _ = j₂ (algebraMap v₂.toValuationSubring L₂ t) := by
            rw [IsScalarTower.algebraMap_apply v₂.toValuationSubring F₂ L₂]
      ∃ (D₁ : Gal(L₁/F₁) ≃* A) (D₂ : Gal(L₂/F₂) ≃* A)
        (ρ₁ : P₁ →* Gal(L₁/F₁)) (ρ₂ : P₂ →* Gal(L₂/F₂))
        (μ : Gal(L₁/F₁) ≃* Gal(L₂/F₂)),
        ρ₁.comp m₁ = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
          (U₁.genericExtensionMorphism Ω₁) W₁ hW₁ w₁ ∧
        ρ₂.comp m₂ = finiteEtaleGaloisCoverFunctionFieldQuotientMonoidHom
          (U₂.genericExtensionMorphism Ω₂) W₂ hW₂ w₂ ∧
        (∀ γ, D₁ (ρ₁ (m₁ γ)) = c₁ γ) ∧ (∀ γ, D₂ (ρ₂ (m₂ γ)) = c₂ γ) ∧
        (∀ (g : P₁), ρ₂ (e g) = μ (ρ₁ g)) ∧
        (∀ ζ, D₂ (μ ζ) = a (D₁ ζ)) ∧
        ∃ (P₁' : HeightOneSpectrum (Place.integralClosureAt L₁ v₁))
          (P₂' : HeightOneSpectrum (Place.integralClosureAt L₂ v₂)),
          P₁'.asIdeal = absoluteNormalizationPrimeContraction
            (A := v₁.toValuationSubring) (L := L₁) (Omega := Ω₁) Q₁ ∧
          P₂'.asIdeal = absoluteNormalizationPrimeContraction
            (A := v₂.toValuationSubring) (L := L₂) (Omega := Ω₂) Q₂ ∧
          let z₁ : Place.galoisPlaceFiber (L := L₁) v₁ :=
            ⟨Place.placeOfPrime P₁', Place.restrict_placeOfPrime P₁'⟩
          let z₂ : Place.galoisPlaceFiber (L := L₂) v₂ :=
            ⟨Place.placeOfPrime P₂', Place.restrict_placeOfPrime P₂'⟩
          ∃ t : Place.galoisPlaceFiber (L := L₁) v₁ ≃ Place.galoisPlaceFiber (L := L₂) v₂,
            (∀ g, t (ρ₁ g • z₁) = ρ₂ (e g * d⁻¹) • z₂) ∧
            ∀ (ζ : Gal(L₁/F₁)) (z : Place.galoisPlaceFiber (L := L₁) v₁),
              t (ζ • z) = μ ζ • t z

/-- The actual native deck character comparison gives an equivariant
correspondence of the place fibres above specified matching boundary inertia. -/
theorem exists_markedPointedCoverPlaceFiber_equiv
    {U₁ U₂ : Scheme.{u}} [IsIntegral U₁] [IsIntegral U₂]
    [IsNormalIntegral U₁] [IsNormalIntegral U₂]
    [IsLocallyNoetherian U₁] [IsLocallyNoetherian U₂]
    [ConnectedSpace U₁] [ConnectedSpace U₂]
    (Ω₁ Ω₂ : Type u) [Field Ω₁] [Field Ω₂]
    [Algebra U₁.functionField Ω₁] [Algebra U₂.functionField Ω₂]
    [IsSepClosure U₁.functionField Ω₁] [IsSepClosure U₂.functionField Ω₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (W₁ : FiniteEtale U₁) (W₂ : FiniteEtale U₂) [IsConnected W₁] [IsConnected W₂]
    (A : Type v) [CommGroup A] [TopologicalSpace A]
    [Torsor A ((fiber (U₁.genericExtensionMorphism Ω₁)).obj W₁)]
    [Torsor A ((fiber (U₂.genericExtensionMorphism Ω₂)).obj W₂)]
    [SMulCommClass π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) A
      ((fiber (U₁.genericExtensionMorphism Ω₁)).obj W₁)]
    [SMulCommClass π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) A
      ((fiber (U₂.genericExtensionMorphism Ω₂)).obj W₂)]
    (w₁ : (fiber (U₁.genericExtensionMorphism Ω₁)).obj W₁)
    (w₂ : (fiber (U₂.genericExtensionMorphism Ω₂)).obj W₂)
    {P₁ P₂ : Type*} [Group P₁] [Group P₂]
    (m₁ : π₁ᵉᵗ(U₁.genericExtensionMorphism Ω₁) →* P₁)
    (m₂ : π₁ᵉᵗ(U₂.genericExtensionMorphism Ω₂) →* P₂)
    (χ₁ : P₁ →* A) (χ₂ : P₂ →* A)
    (hχ₁ : ∀ g, torsorCharacter (A := A) w₁ g = χ₁ (m₁ g))
    (hχ₂ : ∀ g, torsorCharacter (A := A) w₂ g = χ₂ (m₂ g))
    (e : P₁ ≃* P₂) (a : A ≃* A) (ha : ∀ x, χ₂ (e x) = a (χ₁ x))
    {k : Type u} [Field k] [IsAlgClosed k]
    [Algebra k U₁.functionField] [Algebra k U₂.functionField]
    [IsCurveOver k U₁.functionField] [IsCurveOver k U₂.functionField]
    (v₁ : Place k U₁.functionField) (v₂ : Place k U₂.functionField)
    [Algebra v₁.toValuationSubring Ω₁] [Algebra v₂.toValuationSubring Ω₂]
    [IsScalarTower v₁.toValuationSubring U₁.functionField Ω₁]
    [IsScalarTower v₂.toValuationSubring U₂.functionField Ω₂]
    (Q₁ : Ideal (integralClosure v₁.toValuationSubring Ω₁)) [Q₁.IsMaximal]
    (Q₂ : Ideal (integralClosure v₂.toValuationSubring Ω₂)) [Q₂.IsMaximal]
    (d : P₂) :
    let q₁ := m₁.comp (absoluteGenericGaloisToFundamentalGroup U₁ Ω₁)
    let q₂ := m₂.comp (absoluteGenericGaloisToFundamentalGroup U₂ Ω₂)
    (((Q₁.inertia Gal(Ω₁/U₁.functionField)).map q₁).map e.toMonoidHom).map
        (MulAut.conj d).toMonoidHom =
      (Q₂.inertia Gal(Ω₂/U₂.functionField)).map q₂ →
    MarkedPointedCoverPlaceFiberCorrespondence Ω₁ Ω₂ W₁ W₂ A w₁ w₂ m₁ m₂
      (fun γ => χ₁ (m₁ γ)) (fun γ => χ₂ (m₂ γ)) e a v₁ v₂ Q₁ Q₂ d := by
  intro q₁ q₂ hI
  obtain ⟨hW₁, D₁, ρ₁, hρ₁, hcomp₁, hD₁⟩ := exists_retainedFunctionFieldDeck
    (U₁.genericExtensionMorphism Ω₁) W₁ A w₁ m₁ χ₁ hχ₁
  obtain ⟨hW₂, D₂, ρ₂, hρ₂, hcomp₂, hD₂⟩ := exists_retainedFunctionFieldDeck
    (U₂.genericExtensionMorphism Ω₂) W₂ A w₂ m₂ χ₂ hχ₂
  let : IsGalois W₁ := hW₁
  let : IsIntegral W₁.left := isIntegral_left_of_isConnected_finiteEtale W₁
  let F₁ := U₁.functionField
  let L₁ := W₁.left.functionField
  let : Algebra F₁ L₁ := finiteEtaleFunctionFieldAlgebra W₁
  let : FiniteDimensional F₁ L₁ := finiteDimensional_functionField_of_finiteEtale_isConnected W₁
  let : _root_.IsGalois F₁ L₁ := isGalois_functionField_of_isGalois_finiteEtale W₁ hW₁
  let h₁ : ξ F₁ Ω₁ ≫ U₁.genericExtensionMorphism F₁ = U₁.genericExtensionMorphism Ω₁ := by
    simp only [Scheme.genericExtensionMorphism]
    rw [← Spec.map_comp_assoc]
    congr 1
  let x₁ := (absoluteGenericFiberIso U₁ Ω₁).inv.app W₁ w₁
  let g₁ := genericPointLiftRebase h₁ W₁
    (fiberObjEquivHom (ξ F₁ Ω₁ ≫ U₁.genericExtensionMorphism F₁) W₁ x₁)
  let j₁ := finiteEtaleGenericHomFunctionFieldAlgHom W₁ g₁
  let : Algebra L₁ Ω₁ := j₁.toRingHom.toAlgebra
  let : IsScalarTower F₁ L₁ Ω₁ := by
    apply IsScalarTower.of_algebraMap_eq'
    ext z
    exact (j₁.commutes z).symm
  let : Algebra k L₁ := ((algebraMap F₁ L₁).comp (algebraMap k F₁)).toAlgebra
  let : IsScalarTower k F₁ L₁ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower v₁.toValuationSubring L₁ Ω₁ := by
    apply IsScalarTower.of_algebraMap_eq'
    ext t
    change algebraMap v₁.toValuationSubring Ω₁ t = j₁ (algebraMap v₁.toValuationSubring L₁ t)
    calc
      algebraMap v₁.toValuationSubring Ω₁ t =
          algebraMap F₁ Ω₁ (algebraMap v₁.toValuationSubring F₁ t) :=
        IsScalarTower.algebraMap_apply v₁.toValuationSubring F₁ Ω₁ t
      _ = j₁ (algebraMap F₁ L₁ (algebraMap v₁.toValuationSubring F₁ t)) :=
        (j₁.commutes (algebraMap v₁.toValuationSubring F₁ t)).symm
      _ = j₁ (algebraMap v₁.toValuationSubring L₁ t) := by
        rw [IsScalarTower.algebraMap_apply v₁.toValuationSubring F₁ L₁]
  let : IsGalois W₂ := hW₂
  let : IsIntegral W₂.left := isIntegral_left_of_isConnected_finiteEtale W₂
  let F₂ := U₂.functionField
  let L₂ := W₂.left.functionField
  let : Algebra F₂ L₂ := finiteEtaleFunctionFieldAlgebra W₂
  let : FiniteDimensional F₂ L₂ := finiteDimensional_functionField_of_finiteEtale_isConnected W₂
  let : _root_.IsGalois F₂ L₂ := isGalois_functionField_of_isGalois_finiteEtale W₂ hW₂
  let h₂ : ξ F₂ Ω₂ ≫ U₂.genericExtensionMorphism F₂ = U₂.genericExtensionMorphism Ω₂ := by
    simp only [Scheme.genericExtensionMorphism]
    rw [← Spec.map_comp_assoc]
    congr 1
  let x₂ := (absoluteGenericFiberIso U₂ Ω₂).inv.app W₂ w₂
  let g₂ := genericPointLiftRebase h₂ W₂
    (fiberObjEquivHom (ξ F₂ Ω₂ ≫ U₂.genericExtensionMorphism F₂) W₂ x₂)
  let j₂ := finiteEtaleGenericHomFunctionFieldAlgHom W₂ g₂
  let : Algebra L₂ Ω₂ := j₂.toRingHom.toAlgebra
  let : IsScalarTower F₂ L₂ Ω₂ := by
    apply IsScalarTower.of_algebraMap_eq'
    ext z
    exact (j₂.commutes z).symm
  let : Algebra k L₂ := ((algebraMap F₂ L₂).comp (algebraMap k F₂)).toAlgebra
  let : IsScalarTower k F₂ L₂ := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower v₂.toValuationSubring L₂ Ω₂ := by
    apply IsScalarTower.of_algebraMap_eq'
    ext t
    change algebraMap v₂.toValuationSubring Ω₂ t = j₂ (algebraMap v₂.toValuationSubring L₂ t)
    calc
      algebraMap v₂.toValuationSubring Ω₂ t =
          algebraMap F₂ Ω₂ (algebraMap v₂.toValuationSubring F₂ t) :=
        IsScalarTower.algebraMap_apply v₂.toValuationSubring F₂ Ω₂ t
      _ = j₂ (algebraMap F₂ L₂ (algebraMap v₂.toValuationSubring F₂ t)) :=
        (j₂.commutes (algebraMap v₂.toValuationSubring F₂ t)).symm
      _ = j₂ (algebraMap v₂.toValuationSubring L₂ t) := by
        rw [IsScalarTower.algebraMap_apply v₂.toValuationSubring F₂ L₂]
  have habs₁ : ρ₁.comp q₁ = AlgEquiv.restrictNormalHom (F := F₁) (K₁ := Ω₁) L₁ :=
    retainedFunctionFieldDeck_comp_absoluteGeneric Ω₁ W₁ hW₁ w₁ m₁ ρ₁ hcomp₁
  have habs₂ : ρ₂.comp q₂ = AlgEquiv.restrictNormalHom (F := F₂) (K₁ := Ω₂) L₂ :=
    retainedFunctionFieldDeck_comp_absoluteGeneric Ω₂ W₂ hW₂ w₂ m₂ ρ₂ hcomp₂
  obtain ⟨P₁', hP₁'⟩ := exists_heightOneSpectrum_absoluteNormalizationPrimeContraction
    (L := L₁) v₁ Q₁
  obtain ⟨P₂', hP₂'⟩ := exists_heightOneSpectrum_absoluteNormalizationPrimeContraction
    (L := L₂) v₂ Q₂
  obtain ⟨μ, hμ, hdeck⟩ := exists_retainedFunctionFieldDeckEquiv_of_character_transport
    ρ₁ ρ₂ D₁ D₂ χ₁ χ₂ hD₁ hD₂ e a ha
  obtain ⟨t, htrep, ht⟩ := exists_markedNormalizationPlaceFiber_equiv v₁ v₂ Q₁ Q₂
    P₁' P₂' hP₁' hP₂' q₁ q₂ ρ₁ ρ₂ hρ₁ hρ₂ habs₁ habs₂ e μ hdeck d hI
  exact ⟨hW₁, hW₂, D₁, D₂, ρ₁, ρ₂, μ, hcomp₁, hcomp₂, fun γ => hD₁ (m₁ γ),
    fun γ => hD₂ (m₂ γ), hdeck, hμ,
    P₁', P₂', hP₁', hP₂', t, htrep, ht⟩

end EtaleFundamentalGroups.Inertia
