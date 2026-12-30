/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenus
public import Nyll.AnabelianGeometry.FiniteField.GenusZeroConstantModel
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.Functoriality
public import Nyll.EtaleFundamentalGroups.GaloisCategories.GaloisObjectQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckOverComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismFunctoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGalois
public import Nyll.EtaleFundamentalGroups.GeometricFiber.Functoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCover
public import Nyll.EtaleFundamentalGroups.Inertia.AbsoluteDivisorialFiniteQuotientCompatibility
public import Nyll.EtaleFundamentalGroups.Inertia.FirstCoverNormalizationPoints
public import Nyll.ProCGroups.Abelian.ArithmeticFirstQuotient
public import Nyll.ProCGroups.Abelian.FirstAbelianCovers
public import Nyll.ProCGroups.Abelian.FirstQuotientKernelRelabel
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.ThreeStep.AffineCurves.ThreeStepSchemeDeckDescent
public import Nyll.AlgebraicCurves.Models.SemilinearFunctionFieldIso
public import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion
public import Nyll.GaloisCohomology.Topology.FieldIsomorphismClosure
public import Nyll.GaloisCohomology.Topology.FiniteFieldAbelian
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFieldExtensionConjugacy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismSource
public import Nyll.EtaleFundamentalGroups.Inertia.GenericGaloisMapComparison
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.MarkedSchemeAbelianComparison
public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.FiniteField.MixedQuotient.AffineCurves.MixedAffineCurveReconstruction
public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverHyperbolicity
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.Descent.GaloisCechDescent
public import Nyll.AlgebraicCurves.Models.Construction.GenericSourceFieldPresentation
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FullGroupCoverTransport
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ReconstructionPoint
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# Native deck squares for arbitrary full-group covering transport

A full group isomorphism restricts to any matched normal cover. The literal
covering-group square intertwines ambient deck conjugation. Native closure
pointings differ from the deck pointings by elements of the actual cover
groups; after taking the first quotients, their explicit corrections and
the weak first realization give the inner square needed by scheme rigidity.
There is no requirement that the covering subgroup contain a derived kernel.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open EtaleFundamentalGroups.Inertia ProCGroups.Abelian

namespace AnabelianGeometry.FiniteField

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ S T : Scheme}
  [IsIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  [ConnectedSpace S] [ConnectedSpace T]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  (v₁ : U₁ ⟶ S) (v₂ : U₂ ⟶ T) [IsFiniteEtale v₁] [IsFiniteEtale v₂]

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "x₁" => U₁.genericExtensionMorphism Ω₁
local notation "x₂" => U₂.genericExtensionMorphism Ω₂
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂
local notation "A₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "A₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))

/-- The original generic point is dominant. -/
theorem fullDeckGenericDominant (U : Scheme) [IsIntegral U] :
    IsDominant (U.fromSpecStalk (genericPoint U)) :=
  AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint U

attribute [local instance] AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint

local notation "ξ[" U "]" =>
  Scheme.genericExtensionMorphism U (SeparableClosure (Scheme.functionField U))
local notation "ρ[" k ", " κ ", " c ", " j ", " U "]" =>
  arithmeticFundamentalGroupHom k κ (j ≫ c) (ξ[U])

variable (f : U₁ ≅ U₂) (fbar : X₁ ≅ X₂) (hf : f.hom ≫ j₂ = j₁ ≫ fbar.hom)
  (Φ : U₁.functionField ≃+* U₂.functionField)
  (hsource : U₁.fromSpecStalk (genericPoint U₁) ≫ f.hom =
    Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ U₂.fromSpecStalk (genericPoint U₂))
  (a : SeparableClosure U₁.functionField ≃+* SeparableClosure U₂.functionField)
  (ha : ∀ z, a (algebraMap U₁.functionField (SeparableClosure U₁.functionField) z) =
    algebraMap U₂.functionField (SeparableClosure U₂.functionField) (Φ z))
  (R : ArithmeticFirstQuotient (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker ≃*
    ArithmeticFirstQuotient (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker)
  (hRnative : ∀ σ : Gal(SeparableClosure U₁.functionField/U₁.functionField),
    R (firstNormalizationGaloisMap (SeparableClosure U₁.functionField) (ρ[k, κ, c₁, j₁, U₁]) σ) =
    firstNormalizationGaloisMap (SeparableClosure U₂.functionField) (ρ[k, κ, c₂, j₂, U₂])
      (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ))
  (hhyperbolic : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))
  (e : π₁ᵉᵗ(ξ[U₁] ≫ v₁) ≃ₜ* π₁ᵉᵗ(ξ[U₂] ≫ v₂))
  (r : π₁ᵉᵗ(ξ[U₁]) ≃ₜ* π₁ᵉᵗ(ξ[U₂]))
  (hr : ∀ z, fundamentalGroupHom v₂ (ξ[U₂]) (r z) = e (fundamentalGroupHom v₁ (ξ[U₁]) z))
  (b : ArithmeticFirstQuotient (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker)
  (hrealization : ∀ z : π₁ᵉᵗ(ξ[U₁]),
    R (arithmeticFirstMk (ρ[k, κ, c₁, j₁, U₁]).toMonoidHom.ker z) =
      b * arithmeticFirstMk (ρ[k, κ, c₂, j₂, U₂]).toMonoidHom.ker (r z) * b⁻¹)

include hf hsource ha hRnative hhyperbolic hr hrealization

/-- On arbitrary actual finite covers, the full original group labels and
weak native first realization prove the actual open deck square. Proper deck
extensions, native field and closure maps, and every inner correction are
constructed. No geometric-kernel containment or deck equivariance is assumed. -/
theorem schemeIso_open_deck_square_of_original_full_representatives
    (σ₁ : Aut (FiniteEtale.mk v₁)) (σ₂ : Aut (FiniteEtale.mk v₂))
    (g : π₁ᵉᵗ(x₁ ≫ v₁))
    (hg : (fiber (x₁ ≫ v₁)).map σ₁.asIso.hom
      (liftedFiberPointOverComposite (FiniteEtale.mk v₁) x₁) =
      g.asIso.hom.app (FiniteEtale.mk v₁)
        (liftedFiberPointOverComposite (FiniteEtale.mk v₁) x₁))
    (hh : (fiber (x₂ ≫ v₂)).map σ₂.asIso.hom
      (liftedFiberPointOverComposite (FiniteEtale.mk v₂) x₂) =
      (e g).asIso.hom.app (FiniteEtale.mk v₂)
        (liftedFiberPointOverComposite (FiniteEtale.mk v₂) x₂)) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      σ₁.asIso.hom.left ≫ f.hom = f.hom ≫ σ₂.asIso.hom.left := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  let : Fintype k := Fintype.ofFinite k
  have : IsIntegral (FiniteEtale.mk v₁).left := inferInstanceAs (IsIntegral U₁)
  have : IsIntegral (FiniteEtale.mk v₂).left := inferInstanceAs (IsIntegral U₂)
  let s₁ : U₁ ≅ U₁ := deckSchemeIso (FiniteEtale.mk v₁) σ₁
  let s₂ : U₂ ≅ U₂ := deckSchemeIso (FiniteEtale.mk v₂) σ₂
  let Ψ₁ : F₁ ≃+* F₁ := s₁.hom.functionFieldRingEquivOfIsOpenImmersion.symm
  let Ψ₂ : F₂ ≃+* F₂ := s₂.hom.functionFieldRingEquivOfIsOpenImmersion.symm
  have hsource₁ : p₁ ≫ s₁.hom = Spec.map (CommRingCat.ofHom Ψ₁.symm.toRingHom) ≫ p₁ :=
    (EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk s₁.hom
      (Scheme.Hom.denseRange_of_isOpenImmersion s₁.hom)).symm
  have hsource₂ : p₂ ≫ s₂.hom = Spec.map (CommRingCat.ofHom Ψ₂.symm.toRingHom) ≫ p₂ :=
    (EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk s₂.hom
      (Scheme.Hom.denseRange_of_isOpenImmersion s₂.hom)).symm
  let a₁ := GaloisCohomology.nativeFieldIsoClosureEquiv Ψ₁
  let a₂ := GaloisCohomology.nativeFieldIsoClosureEquiv Ψ₂
  have ha₁ := GaloisCohomology.nativeFieldIsoClosureEquiv_algebraMap Ψ₁
  have ha₂ := GaloisCohomology.nativeFieldIsoClosureEquiv_algebraMap Ψ₂
  let T₁ : π₁ᵉᵗ(x₁) ≃ₜ* π₁ᵉᵗ(x₁) := schemeIsoFieldSourceGroupEquiv Ψ₁ a₁ ha₁ p₁ p₁ s₁ hsource₁
  let T₂ : π₁ᵉᵗ(x₂) ≃ₜ* π₁ᵉᵗ(x₂) := schemeIsoFieldSourceGroupEquiv Ψ₂ a₂ ha₂ p₂ p₂ s₂ hsource₂
  obtain ⟨τ₁, hτ₁⟩ := GaloisCohomology.exists_finiteBaseAutomorphism_of_ringEquiv k Ψ₁
  obtain ⟨τ₂, hτ₂⟩ := GaloisCohomology.exists_finiteBaseAutomorphism_of_ringEquiv k Ψ₂
  let D₁ : A₁ ≃ₜ* A₁ := schemeIsoFieldSourceFirstEquiv Ψ₁ a₁ ha₁ p₁ p₁ s₁ hsource₁
    k κ (j₁ ≫ c₁) (j₁ ≫ c₁)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁)) τ₁ hτ₁
  let D₂ : A₂ ≃ₜ* A₂ := schemeIsoFieldSourceFirstEquiv Ψ₂ a₂ ha₂ p₂ p₂ s₂ hsource₂
    k κ (j₂ ≫ c₂) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ₂ hτ₂
  have hD₁native := schemeIsoFirstNormalizationGaloisMap
    k κ c₁ c₁ j₁ j₁ Ψ₁ τ₁ hτ₁ s₁ hsource₁ a₁ ha₁
  have hD₂native := schemeIsoFirstNormalizationGaloisMap
    k κ c₂ c₂ j₂ j₂ Ψ₂ τ₂ hτ₂ s₂ hsource₂ a₂ ha₂
  obtain ⟨δ₁, hδ₁⟩ := schemeIsoFieldSourceGroupEquiv_deck_inner
    (FiniteEtale.mk v₁) p₁ σ₁ Ψ₁ a₁ ha₁ hsource₁ g hg
  obtain ⟨δ₂, hδ₂⟩ := schemeIsoFieldSourceGroupEquiv_deck_inner
    (FiniteEtale.mk v₂) p₂ σ₂ Ψ₂ a₂ ha₂ hsource₂ (e g) hh
  let inner₁ : π₁ᵉᵗ(x₁) := δ₁
  let inner₂ : π₁ᵉᵗ(x₂) := δ₂
  have sourceInner (z : π₁ᵉᵗ(x₁)) :
      fundamentalGroupHom v₁ x₁ (T₁ z) =
        fundamentalGroupHom v₁ x₁ inner₁ *
          (g⁻¹ * fundamentalGroupHom v₁ x₁ z * g) *
            (fundamentalGroupHom v₁ x₁ inner₁)⁻¹ :=
    hδ₁ z
  have targetInner (z : π₁ᵉᵗ(x₂)) :
      fundamentalGroupHom v₂ x₂ (T₂ z) =
        fundamentalGroupHom v₂ x₂ inner₂ *
          ((e g)⁻¹ * fundamentalGroupHom v₂ x₂ z * e g) *
            (fundamentalGroupHom v₂ x₂ inner₂)⁻¹ :=
    hδ₂ z
  have hcore (z : π₁ᵉᵗ(x₁)) :
      r (T₁ z) = r inner₁ * inner₂⁻¹ * T₂ (r z) * inner₂ * (r inner₁)⁻¹ := by
    let stabilizerEquiv := fundamentalGroupEquivStabilizerOfLift (FiniteEtale.mk v₂) x₂
    have representative (w : π₁ᵉᵗ(x₂)) : (stabilizerEquiv w).val = fundamentalGroupHom v₂ x₂ w :=
      fundamentalGroupEquivStabilizerOfLift_coe (FiniteEtale.mk v₂) x₂ w
    apply stabilizerEquiv.injective
    apply Subtype.ext
    simp only [representative, map_mul, map_inv, hr, sourceInner, targetInner]
    group
    rfl
  let δ : A₂ := (D₂ b * arithmeticFirstMk (π₂).toMonoidHom.ker inner₂) *
    (b * arithmeticFirstMk (π₂).toMonoidHom.ker (r inner₁))⁻¹
  have sourceFirst (z : π₁ᵉᵗ(x₁)) :
      D₁ (arithmeticFirstMk (π₁).toMonoidHom.ker z) =
        arithmeticFirstMk (π₁).toMonoidHom.ker (T₁ z) :=
    schemeIsoFieldSourceFirstEquiv_mk Ψ₁ a₁ ha₁ p₁ p₁ s₁ hsource₁
      k κ (j₁ ≫ c₁) (j₁ ≫ c₁)
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
      (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁)) τ₁ hτ₁ z
  have targetFirst (z : π₁ᵉᵗ(x₂)) :
      D₂ (arithmeticFirstMk (π₂).toMonoidHom.ker z) =
        arithmeticFirstMk (π₂).toMonoidHom.ker (T₂ z) :=
    schemeIsoFieldSourceFirstEquiv_mk Ψ₂ a₂ ha₂ p₂ p₂ s₂ hsource₂
      k κ (j₂ ≫ c₂) (j₂ ≫ c₂)
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂))
      (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ₂ hτ₂ z
  have hinner (z : A₁) : D₂ (R z) = δ * R (D₁ z) * δ⁻¹ := by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (arithmeticFirstKernel (π₁).toMonoidHom.ker) z
    change D₂ (R (arithmeticFirstMk (π₁).toMonoidHom.ker z)) =
      δ * R (D₁ (arithmeticFirstMk (π₁).toMonoidHom.ker z)) * δ⁻¹
    rw [hrealization z, map_mul, map_mul, map_inv, targetFirst, sourceFirst,
      hrealization (T₁ z), hcore z]
    simp only [map_mul, map_inv]
    dsimp only [δ]
    group
  obtain ⟨t₁, ht₁⟩ := Scheme.exists_compactificationIso_of_finite_base c₁ c₁ j₁ j₁ s₁
  obtain ⟨t₂, ht₂⟩ := Scheme.exists_compactificationIso_of_finite_base c₂ c₂ j₂ j₂ s₂
  exact (schemeIso_deck_square_of_native_first_inner k κ c₁ c₂ j₁ j₂
    f fbar hf s₁ s₂ t₁ t₂ ht₁.symm ht₂.symm Φ Ψ₁ Ψ₂ hsource hsource₁ hsource₂
    a a₁ a₂ ha ha₁ ha₂ R D₁.toMulEquiv D₂.toMulEquiv hRnative hD₁native hD₂native
    hhyperbolic δ hinner).1

omit hf hhyperbolic hr [Finite k] [IsSepClosed κ] [IsAlgClosed κ]
  [IsIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂] [IsAffine U₂] [IsNormalIntegral U₂]
  [ConnectedSpace T] [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]
  [IsFiniteEtale v₂] in
/-- The reconstructed native first realization over a cover's full constants
is a realization for descent to the original finite base and any fixed base
point. The actual field-source map supplies the covering-group action, while
the actual constant-field square identifies its geometric kernel. Neither
an original-base first comparison nor a quotient identification is assumed. -/
theorem exists_cover_first_realization_over_original_base
    (k₀ : Type) [Field k₀] [Finite k₀]
    [Algebra k₀ k] [Algebra k₀ κ] [IsScalarTower k₀ k κ] [IsSepClosure k₀ κ]
    (cT : T ⟶ Spec (.of k₀))
    (hv₂ : v₂ ≫ cT = (j₂ ≫ c₂) ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))
    {ΩT : Type} [Field ΩT] [IsSepClosed ΩT]
    (t : Spec (.of ΩT) ⟶ T) (sB : fiber (x₂ ≫ v₂) ≅ fiber t) :
    ∃ d : ArithmeticFirstQuotient
        ((arithmeticFundamentalGroupHom k₀ κ cT t).comp
          (autHomOfCompIso (pullback v₂) (pullbackFiberIso v₂ x₂ ≪≫ sB))).toMonoidHom.ker,
      ∀ z : π₁ᵉᵗ(x₁),
        arithmeticFirstMk
            ((arithmeticFundamentalGroupHom k₀ κ cT t).comp
              (autHomOfCompIso (pullback v₂) (pullbackFiberIso v₂ x₂ ≪≫ sB))).toMonoidHom.ker
            (autHomOfCompIso (pullback f.hom)
              (schemeIsoFieldSourceFiberIso Φ a ha p₁ p₂ f hsource) z) =
          d * arithmeticFirstMk
            ((arithmeticFundamentalGroupHom k₀ κ cT t).comp
              (autHomOfCompIso (pullback v₂) (pullbackFiberIso v₂ x₂ ≪≫ sB))).toMonoidHom.ker
            (r z) * d⁻¹ := by
  have hk := arithmeticFundamentalGroupHom_fieldExtension_fiberIso_ker
    k₀ k κ cT (j₂ ≫ c₂) v₂ hv₂ x₂ t sB
  let relabel := arithmeticFirstKernelRelabel hk.symm
  refine ⟨relabel b, fun z => ?_⟩
  have hnative : arithmeticFirstMk (π₂).toMonoidHom.ker
      (schemeIsoFieldSourceGroupEquiv Φ a ha p₁ p₂ f hsource z) =
      R (arithmeticFirstMk (π₁).toMonoidHom.ker z) := by
    obtain ⟨σ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective F₁ Ω₁ p₁ z
    rw [schemeIsoFieldSourceGroupEquiv_galois]
    have sourceGalois := DFunLike.congr_fun
      (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U₁ Ω₁) σ
    have targetGalois := DFunLike.congr_fun
      (absoluteGenericGaloisToFundamentalGroup_eq_fieldSourceAbsoluteGaloisHom U₂ Ω₂)
      (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ)
    exact (congrArg (arithmeticFirstMk (π₂).toMonoidHom.ker) targetGalois.symm).trans
      ((hRnative σ).symm.trans
        (congrArg (fun g => R (arithmeticFirstMk (π₁).toMonoidHom.ker g)) sourceGalois))
  have presentation := schemeIsoFieldSourceGroupEquiv_eq_autHom Φ a ha p₁ p₂ f hsource z
  have representatives := congrArg
    (fun w : π₁ᵉᵗ(x₂) => relabel (arithmeticFirstMk (π₂).toMonoidHom.ker w)) presentation
  have transported := representatives.symm.trans (congrArg relabel (hnative.trans (hrealization z)))
  let actual : π₁ᵉᵗ(x₂) := autHomOfCompIso (pullback f.hom)
    (schemeIsoFieldSourceFiberIso Φ a ha p₁ p₂ f hsource) z
  have movedRepresentative := arithmeticFirstKernelRelabel_apply_mk hk.symm actual
  have conjugated := movedRepresentative.symm.trans transported
  simpa only [relabel, map_mul, map_inv, arithmeticFirstKernelRelabel_apply_mk] using conjugated

omit hf hsource ha hRnative hhyperbolic hr hrealization

section Reconstruction

open ProCGroups.Abelian.MixedAbelianProSigma

/-- The original geometric kernel of a compact covering group is compact. -/
local instance fullReconstructionKernelCompact
    {P Γ : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
    (π : P →ₜ* Γ) : CompactSpace π.toMonoidHom.ker :=
  (ProCGroups.ContinuousMonoidHom.isClosed_ker π).isClosedEmbedding_subtypeVal.compactSpace

include hr in
/-- Original full-group transport reconstructs an actual matched Galois
cover and descends it, retaining its native first realization. For every
pointing of the descended base map, the actual reconstructed cover supplies
an intertwining point with the original full-group deck labels. All cover
maps and finite-level pointings are constructed, not assumed. -/
theorem exists_descended_full_cover_reconstruction_with_pointing
    [IsNormalIntegral X₁] [IsAffine U₁] [GeometricallyIntegral c₁]
    [GeometricallyConnected (j₁ ≫ c₁)]
    [IsGalois (FiniteEtale.mk v₁)] [IsGalois (FiniteEtale.mk v₂)]
    [Surjective v₁] [Surjective v₂]
    (hmark : ∀ z, π₂ (r z) = π₁ z)
    (hthree : 3 ≤ Nat.card (GeometricBoundaryPoint k κ c₁ j₁)) :
    ∃ (Φ : F₁ ≃+* F₂) (fbar : X₁ ≅ X₂) (f : U₁ ≅ U₂)
      (_hsource : p₁ ≫ f.hom = Spec.map (CommRingCat.ofHom Φ.symm.toRingHom) ≫ p₂)
      (a : Ω₁ ≃+* Ω₂)
      (ha : ∀ z, a (algebraMap F₁ Ω₁ z) = algebraMap F₂ Ω₂ (Φ z))
      (R : A₁ ≃* A₂),
      (∀ σ : Gal(Ω₁/F₁), R (firstNormalizationGaloisMap Ω₁ π₁ σ) =
        firstNormalizationGaloisMap Ω₂ π₂ (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ)) ∧
      f.hom ≫ j₂ = j₁ ≫ fbar.hom ∧
      ∃ b : A₂,
        (∀ z : π₁ᵉᵗ(x₁), R (arithmeticFirstMk (π₁).toMonoidHom.ker z) =
          b * arithmeticFirstMk (π₂).toMonoidHom.ker (r z) * b⁻¹) ∧
        ∃ I : S ≅ T, v₁ ≫ I.hom = f.hom ≫ v₂ ∧
          ∀ tI : pullback I.hom ⋙ fiber (x₁ ≫ v₁) ≅ fiber (x₂ ≫ v₂),
            ∃ y : (fiber (x₂ ≫ v₂)).obj (FiniteEtale.mk v₂),
              ∀ g : π₁ᵉᵗ(x₁ ≫ v₁), autHomOfCompIso (pullback I.hom) tI g • y =
                (fiber (x₂ ≫ v₂)).map
                  ((galoisObjectQuotientMonoidHom (fiber (x₂ ≫ v₂)) π₁ᵉᵗ(x₂ ≫ v₂)
                    (FiniteEtale.mk v₂) (liftedFiberPointOverComposite (FiniteEtale.mk v₂) x₂)
                    (e g)).unop.asIso.hom) y := by
  let baseAlgebra₁ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
  let baseAlgebra₂ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
  let : Fintype k := Fintype.ofFinite k
  have : SmoothOfRelativeDimension 1 (j₁ ≫ c₁) := smoothOfRelativeDimension_comp 0 1 j₁ c₁
  let data := CurveModel.genericFieldSourceRatFuncAlgebra (j₁ ≫ c₁) p₁
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
  let : Algebra (RatFunc k) F₁ := data.val
  have : IsScalarTower k (RatFunc k) F₁ := data.property.1
  have : FunctionField k F₁ := data.property.2.1
  have hker : (π₁).toMonoidHom.ker.map r.toMonoidHom = (π₂).toMonoidHom.ker := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hmark w).trans hw
    · intro hz
      refine ⟨r.symm z, ?_, r.apply_symm_apply z⟩
      change π₁ (r.symm z) = 1
      rw [← hmark, r.apply_symm_apply]
      exact hz
  let q := arithmeticCongr Set.univ (π₁).toMonoidHom.ker (π₂).toMonoidHom.ker r hker
  have hq (z) : arithmeticProjection Set.univ π₂ (q z) = arithmeticProjection Set.univ π₁ z :=
    arithmeticCongr_over_base Set.univ π₁ π₂ r hker hmark z
  have hhyper₁ : 0 < 2 * (SmoothProperCurve.geometricGenus k c₁ : ℤ) - 2 +
      (Nat.card (GeometricBoundaryPoint k κ c₁ j₁) : ℤ) := by omega
  have hhyper₂ := (hyperbolic_iff_of_marked_mixed k κ c₁ c₂ j₁ j₂ x₁ x₂
    Set.univ q hq).mp hhyper₁
  obtain ⟨n, hn, hnPrime⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  let ℓ : ℕ+ := ⟨n, hnPrime.pos⟩
  have : Fact (ℓ : ℕ).Prime := ⟨hnPrime⟩
  have hchar : (ℓ : ℕ) ≠ ringChar k := by change n ≠ ringChar k; omega
  obtain ⟨Φ, τ, hconstants, fbar, f, hsource, a, ha, _, hf, _, _, b, hb⟩ :=
    finiteField_mixed_reconstruction k κ c₁ c₂ j₁ j₂ Set.univ ℓ (Set.mem_univ _)
      (ringChar k) hchar q hq hhyper₁ hhyper₂ hthree
  let R := schemeIsoFieldSourceFirstEquiv Φ a ha p₁ p₂ f hsource
    k κ (j₁ ≫ c₁) (j₂ ≫ c₂)
    (fromSpecStalk_genericPoint_comp_base (j₁ ≫ c₁))
    (fromSpecStalk_genericPoint_comp_base (j₂ ≫ c₂)) τ hconstants
  have hRnative := schemeIsoFirstNormalizationGaloisMap
    k κ c₁ c₂ j₁ j₂ Φ τ hconstants f hsource a ha
  have hrep (z : π₁ᵉᵗ(x₁)) : firstEquivOfMarked Set.univ π₁ π₂ q hq
      (arithmeticFirstMk (π₁).toMonoidHom.ker z) =
        arithmeticFirstMk (π₂).toMonoidHom.ker (r z) := by
    change firstEquivOfMarked Set.univ π₁ π₂ q hq
      (firstProjection _ Set.univ (arithmeticMk Set.univ _ z)) = _
    rw [firstEquivOfMarked_firstProjection]
    rfl
  have hreal (z : π₁ᵉᵗ(x₁)) : R (arithmeticFirstMk (π₁).toMonoidHom.ker z) =
      b.val⁻¹ * arithmeticFirstMk (π₂).toMonoidHom.ker (r z) * (b.val⁻¹)⁻¹ := by
    rw [inv_inv, ← hrep]
    exact hb _
  obtain ⟨θ, hθ⟩ := exists_deckEquiv_of_full_pointed_group_square
    (FiniteEtale.mk v₁) (FiniteEtale.mk v₂) x₁ x₂ e r hr
  have hsquare (σ : Aut (FiniteEtale.mk v₁)) :
      σ.asIso.hom.left ≫ f.hom = f.hom ≫ (θ σ).asIso.hom.left := by
    obtain ⟨g, hg, hh⟩ := hθ σ
    exact schemeIso_open_deck_square_of_original_full_representatives k κ c₁ c₂ j₁ j₂ v₁ v₂
      f fbar hf Φ hsource a ha R.toMulEquiv hRnative hhyper₂ e r hr b.val⁻¹ hreal
      σ (θ σ) g hg hh
  have : Surjective (FiniteEtale.mk v₁).hom := inferInstanceAs (Surjective v₁)
  have : Surjective (FiniteEtale.mk v₂).hom := inferInstanceAs (Surjective v₂)
  obtain ⟨I, hI, _⟩ := ArithmeticIsomorphisms.exists_unique_schemeIso_of_galois_cover_equivariant
    (FiniteEtale.mk v₁) (FiniteEtale.mk v₂) f θ hsquare
  refine ⟨Φ, fbar, f, hsource, a, ha, R.toMulEquiv, hRnative, hf, b.val⁻¹, hreal, I, hI, ?_⟩
  intro tI
  apply exists_intertwiningPoint_of_scheme_deck_square (x₁ ≫ v₁) (x₂ ≫ v₂) I.hom tI e
    (FiniteEtale.mk v₁) (FiniteEtale.mk v₂)
    (liftedFiberPointOverComposite (FiniteEtale.mk v₁) x₁)
    (liftedFiberPointOverComposite (FiniteEtale.mk v₂) x₂) f.hom hI
  intro g
  exact schemeIso_open_deck_square_of_original_full_representatives k κ c₁ c₂ j₁ j₂ v₁ v₂
    f fbar hf Φ hsource a ha R.toMulEquiv hRnative hhyper₂ e r hr b.val⁻¹ hreal
    _ _ g
    (galoisObjectQuotientMonoidHom_evaluation (fiber (x₁ ≫ v₁)) π₁ᵉᵗ(x₁ ≫ v₁)
      (FiniteEtale.mk v₁) (liftedFiberPointOverComposite (FiniteEtale.mk v₁) x₁) g)
    (galoisObjectQuotientMonoidHom_evaluation (fiber (x₂ ≫ v₂)) π₁ᵉᵗ(x₂ ≫ v₂)
      (FiniteEtale.mk v₂) (liftedFiberPointOverComposite (FiniteEtale.mk v₂) x₂) (e g))

end Reconstruction

end AnabelianGeometry.FiniteField
