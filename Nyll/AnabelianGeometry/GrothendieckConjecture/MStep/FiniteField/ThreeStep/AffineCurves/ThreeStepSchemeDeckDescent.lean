/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.FirstQuotientSchemeRigidity
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldIsomorphismFunctoriality
public import Nyll.ProCGroups.Abelian.ArithmeticThreeStepCovers
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality

/-!
# Actual scheme deck squares from three-step first realization

An inner realization on the first quotient and the original three-step
conjugation formulas determine the deck square on the actual curves. The
native field and closure maps compose with the scheme maps. First-inner
rigidity identifies the two actual composite schemes without a hypothesis
on their coefficient automorphisms, including arithmetic decks that act
nontrivially on the full finite constant field.
No deck invariance of the reconstructed isomorphism is presupposed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve AlgebraicCurve
open EtaleFundamentalGroups.Inertia
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.FiniteField

attribute [local instance]
  threeStepOpenSubgroupTopologicalGroup
  threeStepOpenSubgroupCompact
  threeStepKernelCompact

universe u v

variable (k κ : Type) [Field k] [Finite k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ] [IsSepClosed κ] [IsAlgClosed κ]
  {X₁ X₂ U₁ U₂ : Scheme}
  [IsIntegral X₁] [IsIntegral X₂] [IsNormalIntegral X₂]
  [IsIntegral U₁] [IsNormalIntegral U₁]
  [IsAffine U₂] [IsIntegral U₂] [IsNormalIntegral U₂]
  (c₁ : X₁ ⟶ Spec (.of k)) (c₂ : X₂ ⟶ Spec (.of k))
  [IsProper c₁] [SmoothOfRelativeDimension 1 c₁]
  [IsProper c₂] [SmoothOfRelativeDimension 1 c₂] [GeometricallyIntegral c₂]
  (j₁ : U₁ ⟶ X₁) (j₂ : U₂ ⟶ X₂)
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [GeometricallyConnected (j₂ ≫ c₂)]

local notation "F₁" => U₁.functionField
local notation "F₂" => U₂.functionField
local notation "Ω₁" => SeparableClosure F₁
local notation "Ω₂" => SeparableClosure F₂
local notation "p₁" => U₁.fromSpecStalk (genericPoint U₁)
local notation "p₂" => U₂.fromSpecStalk (genericPoint U₂)
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁)
  (U₁.genericExtensionMorphism Ω₁)
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
  (U₂.genericExtensionMorphism Ω₂)
local notation "A₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))
local notation "A₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂))

variable (f : U₁ ≅ U₂) (fbar : X₁ ≅ X₂) (hf : f.hom ≫ j₂ = j₁ ≫ fbar.hom)
  (s₁ : U₁ ≅ U₁) (s₂ : U₂ ≅ U₂)
  (t₁ : X₁ ≅ X₁) (t₂ : X₂ ≅ X₂)
  (hs₁ : s₁.hom ≫ j₁ = j₁ ≫ t₁.hom)
  (hs₂ : s₂.hom ≫ j₂ = j₂ ≫ t₂.hom)
  (Φ : (U₁.functionField) ≃+* (U₂.functionField)) (Ψ₁ : (U₁.functionField) ≃+* (U₁.functionField))
    (Ψ₂ : (U₂.functionField) ≃+* (U₂.functionField))
  (hsource : (U₁.fromSpecStalk (genericPoint U₁)) ≫ f.hom = Spec.map (CommRingCat.ofHom
    Φ.symm.toRingHom) ≫ (U₂.fromSpecStalk (genericPoint U₂)))
  (hsource₁ : (U₁.fromSpecStalk (genericPoint U₁)) ≫ s₁.hom = Spec.map (CommRingCat.ofHom
    Ψ₁.symm.toRingHom) ≫ (U₁.fromSpecStalk (genericPoint U₁)))
  (hsource₂ : (U₂.fromSpecStalk (genericPoint U₂)) ≫ s₂.hom = Spec.map (CommRingCat.ofHom
    Ψ₂.symm.toRingHom) ≫ (U₂.fromSpecStalk (genericPoint U₂)))
  (a : (SeparableClosure (U₁.functionField)) ≃+* (SeparableClosure (U₂.functionField))) (b₁ :
    (SeparableClosure (U₁.functionField)) ≃+* (SeparableClosure (U₁.functionField))) (b₂ :
    (SeparableClosure (U₂.functionField)) ≃+* (SeparableClosure (U₂.functionField)))
  (ha : ∀ x, a (algebraMap (U₁.functionField) (SeparableClosure (U₁.functionField)) x) = algebraMap
    (U₂.functionField) (SeparableClosure (U₂.functionField)) (Φ x))
  (hb₁ : ∀ x, b₁ (algebraMap (U₁.functionField) (SeparableClosure (U₁.functionField)) x) =
    algebraMap (U₁.functionField) (SeparableClosure (U₁.functionField)) (Ψ₁ x))
  (hb₂ : ∀ x, b₂ (algebraMap (U₂.functionField) (SeparableClosure (U₂.functionField)) x) =
    algebraMap (U₂.functionField) (SeparableClosure (U₂.functionField)) (Ψ₂ x))
  (R : (ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism (SeparableClosure
    (U₁.functionField))))))) ≃* (ArithmeticFirstQuotient (MonoidHom.ker
    (ContinuousMonoidHom.toMonoidHom (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
    (U₂.genericExtensionMorphism (SeparableClosure (U₂.functionField)))))))) (D₁ : MulAut
    (ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism (SeparableClosure
    (U₁.functionField)))))))) (D₂ : MulAut (ArithmeticFirstQuotient (MonoidHom.ker
    (ContinuousMonoidHom.toMonoidHom (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂)
    (U₂.genericExtensionMorphism (SeparableClosure (U₂.functionField))))))))
  (hRnative : ∀ σ : Gal((SeparableClosure (U₁.functionField))/(U₁.functionField)), R
    (firstNormalizationGaloisMap (SeparableClosure (U₁.functionField))
    (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism (SeparableClosure
    (U₁.functionField)))) σ) =
    firstNormalizationGaloisMap (SeparableClosure (U₂.functionField)) (arithmeticFundamentalGroupHom
      k κ (j₂ ≫ c₂) (U₂.genericExtensionMorphism (SeparableClosure (U₂.functionField))))
      (FunctionField.nativeFieldIsoGaloisEquiv Φ a ha σ))
  (hD₁native : ∀ σ : Gal((SeparableClosure (U₁.functionField))/(U₁.functionField)), D₁
    (firstNormalizationGaloisMap (SeparableClosure (U₁.functionField))
    (arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism (SeparableClosure
    (U₁.functionField)))) σ) =
    firstNormalizationGaloisMap (SeparableClosure (U₁.functionField)) (arithmeticFundamentalGroupHom
      k κ (j₁ ≫ c₁) (U₁.genericExtensionMorphism (SeparableClosure (U₁.functionField))))
      (FunctionField.nativeFieldIsoGaloisEquiv Ψ₁ b₁ hb₁ σ))
  (hD₂native : ∀ σ : Gal((SeparableClosure (U₂.functionField))/(U₂.functionField)), D₂
    (firstNormalizationGaloisMap (SeparableClosure (U₂.functionField))
    (arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) (U₂.genericExtensionMorphism (SeparableClosure
    (U₂.functionField)))) σ) =
    firstNormalizationGaloisMap (SeparableClosure (U₂.functionField)) (arithmeticFundamentalGroupHom
      k κ (j₂ ≫ c₂) (U₂.genericExtensionMorphism (SeparableClosure (U₂.functionField))))
      (FunctionField.nativeFieldIsoGaloisEquiv Ψ₂ b₂ hb₂ σ))
  (hhyperbolic : 0 < 2 * (SmoothProperCurve.geometricGenus k c₂ : ℤ) - 2 +
    (Nat.card (GeometricBoundaryPoint k κ c₂ j₂) : ℤ))

include hf hs₁ hs₂ hsource hsource₁ hsource₂ ha hb₁ hb₂ hRnative hD₁native hD₂native hhyperbolic in
/-- Native first maps commuting up to one inner correction force the actual
open and proper scheme deck squares. This common rigidity step applies to
both arbitrary full-group covers and covers detected by a solvable quotient. -/
theorem schemeIso_deck_square_of_native_first_inner
    (δ : A₂) (hinner : ∀ z : A₁, D₂ (R z) = δ * R (D₁ z) * δ⁻¹) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      s₁.hom ≫ f.hom = f.hom ≫ s₂.hom ∧
        t₁.hom ≫ fbar.hom = fbar.hom ≫ t₂.hom := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  have hleftSource := schemeIsoFieldSource_comp_source Ψ₁ Φ p₁ p₁ p₂ s₁ f hsource₁ hsource
  have hrightSource := schemeIsoFieldSource_comp_source Φ Ψ₂ p₁ p₂ p₂ f s₂ hsource hsource₂
  have hleftClosure := schemeIsoFieldSource_comp_closure Ψ₁ Φ b₁ a hb₁ ha
  have hrightClosure := schemeIsoFieldSource_comp_closure Φ Ψ₂ a b₂ ha hb₂
  have hleftNative (σ : Gal(Ω₁/F₁)) :
      (D₁.trans R) (firstNormalizationGaloisMap Ω₁ π₁ σ) =
        firstNormalizationGaloisMap Ω₂ π₂
          (FunctionField.nativeFieldIsoGaloisEquiv (Ψ₁.trans Φ) (b₁.trans a) hleftClosure σ) := by
    change R (D₁ (firstNormalizationGaloisMap Ω₁ π₁ σ)) = _
    rw [hD₁native, hRnative]
    apply congrArg (firstNormalizationGaloisMap Ω₂ π₂)
    apply AlgEquiv.ext
    intro z
    simp only [FunctionField.nativeFieldIsoGaloisEquiv_apply,
      RingEquiv.trans_apply, RingEquiv.symm_trans_apply]
  have hrightNative (σ : Gal(Ω₁/F₁)) :
      (R.trans D₂) (firstNormalizationGaloisMap Ω₁ π₁ σ) =
        firstNormalizationGaloisMap Ω₂ π₂
          (FunctionField.nativeFieldIsoGaloisEquiv (Φ.trans Ψ₂) (a.trans b₂) hrightClosure σ) := by
    change D₂ (R (firstNormalizationGaloisMap Ω₁ π₁ σ)) = _
    rw [hRnative, hD₂native]
    apply congrArg (firstNormalizationGaloisMap Ω₂ π₂)
    apply AlgEquiv.ext
    intro z
    simp only [FunctionField.nativeFieldIsoGaloisEquiv_apply,
      RingEquiv.trans_apply, RingEquiv.symm_trans_apply]
  have hleftOpen : (s₁ ≪≫ f).hom ≫ j₂ = j₁ ≫ (t₁ ≪≫ fbar).hom := by
    change (s₁.hom ≫ f.hom) ≫ j₂ = j₁ ≫ (t₁.hom ≫ fbar.hom)
    rw [Category.assoc, hf, ← Category.assoc, hs₁, Category.assoc]
  have hrightOpen : (f ≪≫ s₂).hom ≫ j₂ = j₁ ≫ (fbar ≪≫ t₂).hom := by
    change (f.hom ≫ s₂.hom) ≫ j₂ = j₁ ≫ (fbar.hom ≫ t₂.hom)
    rw [Category.assoc, hs₂, ← Category.assoc, hf, Category.assoc]
  obtain ⟨hopen, hproper⟩ := schemeIso_eq_of_first_inner_without_scalar_assumptions
    k κ c₁ c₂ j₁ j₂ (s₁ ≪≫ f) (f ≪≫ s₂) (t₁ ≪≫ fbar) (fbar ≪≫ t₂)
    hleftOpen hrightOpen (Ψ₁.trans Φ) (Φ.trans Ψ₂) hleftSource hrightSource
    (b₁.trans a) (a.trans b₂) hleftClosure hrightClosure
    (D₁.trans R) (R.trans D₂) hleftNative hrightNative hhyperbolic
    δ hinner
  exact ⟨congrArg Iso.hom hopen, congrArg Iso.hom hproper⟩

variable {P Q : Type u}
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [T2Space Γ]
  (πP : P →ₜ* Γ) (πQ : Q →ₜ* Γ)
  (e : ArithmeticThreeStepQuotient πP.toMonoidHom.ker ≃ₜ*
    ArithmeticThreeStepQuotient πQ.toMonoidHom.ker)
  (he : ∀ z, arithmeticThreeStepProjection πQ (e z) = arithmeticThreeStepProjection πP z)
  (H : OpenSubgroup (ArithmeticThreeStepQuotient πP.toMonoidHom.ker)) [H.toSubgroup.Normal]
  (hfirst : arithmeticFirstKernel (arithmeticThreeStepProjection πP).toMonoidHom.ker ≤
    H.toSubgroup) (sigma : Set ℕ)

local notation "ρP" => threeStepCoverOriginalProjection πP H
local notation "ρQ" => threeStepCoverOriginalProjection πQ (transportThreeStepCover πP πQ e H)
local notation "C₁" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom ρP))
local notation "C₂" => ArithmeticFirstQuotient (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom ρQ))
local notation "E" => threeStepCoverFirstTransport πP πQ e he H hfirst sigma

include hf hs₁ hs₂ hsource hsource₁ hsource₂ ha hb₁ hb₂ hRnative hD₁native hD₂native hhyperbolic in
/-- Matching original three-step deck labels, their native pointing
corrections and a first-inner realization prove the actual open and proper
scheme deck squares. The subgroup identifications are those of the original
pointed covers; no equivariance of the reconstructed scheme map is assumed. -/
theorem schemeIso_deck_square_of_threeStep_first_realization
    (ι₁ : A₁ ≃* C₁) (ι₂ : A₂ ≃* C₂)
    (g : P) (h : Q)
    (hgh : arithmeticThreeStepMk πQ.toMonoidHom.ker h =
      e (arithmeticThreeStepMk πP.toMonoidHom.ker g))
    (δP : C₁) (δQ cR : C₂)
    (hdP : ∀ x : threeStepCoverPreimage πP H,
      ι₁ (D₁ (ι₁.symm (arithmeticFirstMk (ρP).toMonoidHom.ker x))) =
        δP * arithmeticFirstMk (ρP).toMonoidHom.ker (MulAut.conjNormal g x) * δP⁻¹)
    (hdQ : ∀ y : threeStepCoverPreimage πQ (transportThreeStepCover πP πQ e H),
      ι₂ (D₂ (ι₂.symm (arithmeticFirstMk (ρQ).toMonoidHom.ker y))) =
        δQ * arithmeticFirstMk (ρQ).toMonoidHom.ker (MulAut.conjNormal h y) * δQ⁻¹)
    (hrealization : ∀ z : C₁, ι₂ (R (ι₁.symm z)) = cR * E z * cR⁻¹) :
    let _ : Algebra k F₁ := (baseToFunctionField (j₁ ≫ c₁)).toAlgebra
    let _ : Algebra k F₂ := (baseToFunctionField (j₂ ≫ c₂)).toAlgebra
    ∀ [Algebra (RatFunc k) F₁] [IsScalarTower k (RatFunc k) F₁] [FunctionField k F₁],
      s₁.hom ≫ f.hom = f.hom ≫ s₂.hom ∧
        t₁.hom ≫ fbar.hom = fbar.hom ≫ t₂.hom := by
  intro baseAlgebra₁ baseAlgebra₂ rationalAlgebra rationalTower functionField
  obtain ⟨δ, hδ⟩ := threeStepCoverFirstTransport_inner_deck_square
    πP πQ e he H hfirst sigma g h hgh
    (ι₁.symm.trans (D₁.trans ι₁)) (ι₂.symm.trans (D₂.trans ι₂)) δP δQ hdP hdQ
    (ι₁.symm.trans (R.trans ι₂)) cR hrealization
  have hinner (z : A₁) : D₂ (R z) =
      ι₂.symm δ * R (D₁ z) * (ι₂.symm δ)⁻¹ := by
    apply ι₂.injective
    simpa only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
      MulEquiv.symm_apply_apply, map_mul, map_inv] using hδ (ι₁ z)
  exact schemeIso_deck_square_of_native_first_inner k κ c₁ c₂ j₁ j₂
    f fbar hf s₁ s₂ t₁ t₂ hs₁ hs₂ Φ Ψ₁ Ψ₂ hsource hsource₁ hsource₂
    a b₁ b₂ ha hb₁ hb₂ R D₁ D₂ hRnative hD₁native hD₂native hhyperbolic
    (ι₂.symm δ) hinner

end AnabelianGeometry.FiniteField
