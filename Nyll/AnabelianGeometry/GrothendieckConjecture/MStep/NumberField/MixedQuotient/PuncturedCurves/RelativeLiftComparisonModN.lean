/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.SpecializationComparisonModN
public import Nyll.AnabelianGeometry.WeightFiltration.RelativeAbelianModulusOpenNaturality

/-! # The geometric comparison modulo powers for the actual relative lifts -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Tame ProCGroups ProCGroups.ProC ProCGroups.Abelian
open AnabelianGeometry.WeightFiltration

namespace AnabelianGeometry.ArithmeticIsomorphisms

variable {S X Y C D : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
  {K k : Type} [Field K] [Field k] (η : Spec (.of K) ⟶ S) (s : Spec (.of k) ⟶ S)
  (I : X ≅ Y) (hI : I.hom ≫ g = f)
  {Ω₁ Ω₂ Λ₁ Λ₂ : Type} [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂]
  [IsSepClosed Λ₁]
  (xη : Spec (.of Ω₁) ⟶ pullback η f) (yη : Spec (.of Ω₂) ⟶ pullback η g)
  (xs : Spec (.of Λ₁) ⟶ pullback s f) (ys : Spec (.of Λ₂) ⟶ pullback s g)
  [IsIntegral C] [IsIntegral D] [IsIntegral (pullback s f)] [IsIntegral (pullback s g)]
  (c : C ⟶ Spec (.of k)) (d : D ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 d]
  (j : pullback s f ⟶ C) (i : pullback s g ⟶ D) [IsOpenImmersion j] [IsOpenImmersion i]

local notation "Igen" => coefficientBaseChangeSchemeIso η f g I hI
local notation "Iclosed" => coefficientBaseChangeSchemeIso s f g I hI
local notation "A₁" => TopologicalAbelianization (Aut (fiber xη))
local notation "A₂" => TopologicalAbelianization (Aut (fiber yη))
local notation "B₁" => TopologicalAbelianization (π₁ᵗ(c, j, xs))
local notation "B₂" => TopologicalAbelianization (π₁ᵗ(d, i, ys))
local notation "tame₁" => TopologicalAbelianization.map (tameProjection c j xs)
local notation "tame₂" => TopologicalAbelianization.map (tameProjection d i ys)

/-- The actual relative lifts carry the finite-field comparison to the
geometric generic fibre modulo the comparison modulus. -/
theorem coefficientBaseChange_abelianComparison_modN_of_relative_lifts
    (N p : ℕ) [Fact p.Prime] (hN : ¬ p ∣ N)
    [Finite (B₂ ⧸ (powMonoidHom (α := B₂) N).range)]
    (tη : fiber (xη ≫ (Igen).hom) ≅ fiber yη)
    (ts : fiber (xs ≫ (Iclosed).hom) ≅ fiber ys)
    (t₁ : fiber (xη ≫ pullback.snd η f) ≅ fiber (xs ≫ pullback.snd s f))
    (t₂ : fiber (yη ≫ pullback.snd η g) ≅ fiber (ys ≫ pullback.snd s g))
    (r₁ : Aut (fiber (xs ≫ pullback.snd s f)) →ₜ* B₁)
    (r₂ : Aut (fiber (ys ≫ pullback.snd s g)) →ₜ* B₂)
    (hr₁ : ∀ z : Aut (fiber xs), r₁ (fundamentalGroupHom (pullback.snd s f) xs z) =
      tame₁ (TopologicalAbelianization.mk _ z))
    (hr₂ : ∀ z : Aut (fiber ys), r₂ (fundamentalGroupHom (pullback.snd s g) ys z) =
      tame₂ (TopologicalAbelianization.mk _ z))
    (hPrimeTo : Function.Surjective (AbelianProSigmaQuotient.map (Set.singleton p)ᶜ
      (fundamentalGroupHom (pullback.snd s f) xs)))
    (Φη : A₁ ≃ₜ* A₂) (Φs : B₁ ≃ₜ* B₂) (Is : B₁ →ₜ* B₂)
    (hIs : ∀ b : TopologicalAbelianization (Aut (fiber xs)),
      Is (tame₁ b) = tame₂ (geometricAbelianMap xs ys (Iclosed).hom ts b)) :
    let α₁ := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₁)).comp
      (fundamentalGroupHom (pullback.snd η f) xη)
    let α₂ := (ContinuousMonoidHom.toContinuousMonoidHom (continuousConjAut t₂)).comp
      (fundamentalGroupHom (pullback.snd η g) yη)
    let sp₁ := TopologicalAbelianization.lift (r₁.comp α₁)
    let sp₂ := TopologicalAbelianization.lift (r₂.comp α₂)
    Function.Surjective sp₂ →
    HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) sp₂.toMonoidHom.ker →
    (∀ a : A₁, sp₂ (Φη a) = Φs (sp₁ a)) →
    (∀ b : TopologicalAbelianization (Aut (fiber xs)),
      let q := QuotientGroup.mk' (powMonoidHom (α := B₂) N).range
      q (tame₂ (geometricAbelianMap xs ys (Iclosed).hom ts b)) = q (Φs (tame₁ b))) →
    ∀ a : A₁, let q := QuotientGroup.mk' (powMonoidHom (α := A₂) N).range
      q (geometricAbelianMap xη yη (Igen).hom tη a) = q (Φη a) := by
  intro α₁ α₂ sp₁ sp₂ hSurj hProP hSpecΦ hClosed
  have hRep (z : Aut (fiber xs)) : r₂ (fundamentalGroupHom (pullback.snd s g) ys
      (ts.conjAut (fundamentalGroupHom (Iclosed).hom xs z))) =
      Is (r₁ (fundamentalGroupHom (pullback.snd s f) xs z)) := by
    rw [hr₂, hr₁]
    exact (hIs (TopologicalAbelianization.mk _ z)).symm
  have hSpecI := relativeAbelianSpecialization_modPowers_natural_of_openFamily
    (pullback.snd η f) (pullback.snd η g) (pullback.snd s f) (pullback.snd s g)
    (Igen).hom (Iclosed).hom I.hom (coefficientBaseChangeSchemeIso_snd η f g I hI)
    (coefficientBaseChangeSchemeIso_snd s f g I hI) xη yη xs ys tη ts t₁ t₂
    p N hN Is hPrimeTo r₁ r₂ hRep
  exact coefficientBaseChange_abelianComparison_modN_of_openSpecialization
    f g η s I hI xη yη xs ys c d j i N p hN tη ts sp₁ sp₂ hSurj hProP Φη Φs Is
    hIs hSpecI hSpecΦ hClosed

end AnabelianGeometry.ArithmeticIsomorphisms
