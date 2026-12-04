/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.GeometricAbelianCoefficientAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OuterIsomorphisms.SchemeIsoGeometricArithmeticComparison
public import Nyll.EtaleFundamentalGroups.Pi1.Tame.FundamentalGroup
public import Nyll.ProCGroups.Abelian.PrimeToPowerQuotient

/-! # Comparing the actual generic curve isomorphism modulo the specialization modulus -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Tame ProCGroups ProCGroups.ProC ProCGroups.Abelian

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

/-- Agreement modulo the comparison exponent on the open-family isomorphism suffices.
In the two specialization squares, the generic and closed geometric maps
are the actual coefficient base changes of one family isomorphism. Agreement
on the tame closed fibre modulo the comparison modulus therefore gives
agreement on the generic geometric fibre modulo that same modulus. -/
theorem coefficientBaseChange_abelianComparison_modN_of_openSpecialization
    (N p : ℕ) [Fact p.Prime] (hN : ¬ p ∣ N)
    (tη : fiber (xη ≫ (Igen).hom) ≅ fiber yη)
    (ts : fiber (xs ≫ (Iclosed).hom) ≅ fiber ys)
    (sp₁ : A₁ →ₜ* B₁) (sp₂ : A₂ →ₜ* B₂) (hsp₂ : Function.Surjective sp₂)
    (hker₂ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) sp₂.toMonoidHom.ker)
    (Φη : A₁ ≃ₜ* A₂) (Φs : B₁ ≃ₜ* B₂) (Is : B₁ →ₜ* B₂)
    (hIs : ∀ b : TopologicalAbelianization (Aut (fiber xs)),
      Is (tame₁ b) = tame₂ (geometricAbelianMap xs ys (Iclosed).hom ts b))
    (hSpecI : ∀ a : A₁, let q := QuotientGroup.mk' (powMonoidHom (α := B₂) N).range
      q (sp₂ (geometricAbelianMap xη yη (Igen).hom tη a)) = q (Is (sp₁ a)))
    (hSpecΦ : ∀ a : A₁, sp₂ (Φη a) = Φs (sp₁ a))
    (hClosed : ∀ b : TopologicalAbelianization (Aut (fiber xs)),
      let q := QuotientGroup.mk' (powMonoidHom (α := B₂) N).range
      q (tame₂ (geometricAbelianMap xs ys (Iclosed).hom ts b)) = q (Φs (tame₁ b))) :
    ∀ a : A₁, let q := QuotientGroup.mk' (powMonoidHom (α := A₂) N).range
      q (geometricAbelianMap xη yη (Igen).hom tη a) = q (Φη a) := by
  let : TotallyDisconnectedSpace A₂ :=
    totallyDisconnectedSpace_quotient_closedNormal (Subgroup.closedCommutator (Aut (fiber yη)))
      (Subgroup.isClosed_closedCommutator _)
  let E := quotientPowersContinuousMulEquiv sp₂ hsp₂ hker₂ hN
  let r := QuotientGroup.mk' (powMonoidHom (α := B₂) N).range
  intro a q
  have h₁ : Function.Surjective tame₁ := TopologicalAbelianization.surjective_map_of_surjective
    (tameProjection c j xs) (tameProjection_surjective c j xs)
  obtain ⟨b, hb⟩ := h₁ (sp₁ a)
  have hleft : r (sp₂ (geometricAbelianMap xη yη (Igen).hom tη a)) =
      r (tame₂ (geometricAbelianMap xs ys (Iclosed).hom ts b)) :=
    (hSpecI a).trans (congrArg r ((congrArg Is hb.symm).trans (hIs b)))
  have hright : sp₂ (Φη a) = Φs (tame₁ b) := (hSpecΦ a).trans (congrArg Φs hb.symm)
  apply E.injective
  calc
    E (q (geometricAbelianMap xη yη (Igen).hom tη a)) =
        r (sp₂ (geometricAbelianMap xη yη (Igen).hom tη a)) :=
      quotientPowersContinuousMulEquiv_apply_mk sp₂ hsp₂ hker₂ hN _
    _ = r (tame₂ (geometricAbelianMap xs ys (Iclosed).hom ts b)) := hleft
    _ = r (Φs (tame₁ b)) := hClosed b
    _ = r (sp₂ (Φη a)) := congrArg r hright.symm
    _ = E (q (Φη a)) := (quotientPowersContinuousMulEquiv_apply_mk sp₂ hsp₂ hker₂ hN _).symm

/-- In the two specialization squares, the generic and closed geometric maps
are the actual coefficient base changes of one family isomorphism. Agreement
on the tame closed fibre modulo the comparison modulus therefore gives
agreement on the generic geometric fibre modulo that same modulus. -/
theorem coefficientBaseChange_abelianComparison_modN_of_specialization
    (N p : ℕ) [Fact p.Prime] (hN : ¬ p ∣ N)
    (tη : fiber (xη ≫ (Igen).hom) ≅ fiber yη)
    (ts : fiber (xs ≫ (Iclosed).hom) ≅ fiber ys)
    (sp₁ : A₁ →ₜ* B₁) (sp₂ : A₂ →ₜ* B₂) (hsp₂ : Function.Surjective sp₂)
    (hker₂ : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) sp₂.toMonoidHom.ker)
    (Φη : A₁ ≃ₜ* A₂) (Φs : B₁ ≃ₜ* B₂) (Is : B₁ →ₜ* B₂)
    (hIs : ∀ b : TopologicalAbelianization (Aut (fiber xs)),
      Is (tame₁ b) = tame₂ (geometricAbelianMap xs ys (Iclosed).hom ts b))
    (hSpecI : ∀ a : A₁, sp₂ (geometricAbelianMap xη yη (Igen).hom tη a) = Is (sp₁ a))
    (hSpecΦ : ∀ a : A₁, sp₂ (Φη a) = Φs (sp₁ a))
    (hClosed : ∀ b : TopologicalAbelianization (Aut (fiber xs)),
      let q := QuotientGroup.mk' (powMonoidHom (α := B₂) N).range
      q (tame₂ (geometricAbelianMap xs ys (Iclosed).hom ts b)) = q (Φs (tame₁ b))) :
    ∀ a : A₁, let q := QuotientGroup.mk' (powMonoidHom (α := A₂) N).range
      q (geometricAbelianMap xη yη (Igen).hom tη a) = q (Φη a) := by
  exact coefficientBaseChange_abelianComparison_modN_of_openSpecialization
    f g η s I hI xη yη xs ys c d j i N p hN tη ts sp₁ sp₂ hsp₂ hker₂ Φη Φs Is hIs
    (fun a => congrArg (QuotientGroup.mk' (powMonoidHom (α := B₂) N).range) (hSpecI a))
    hSpecΦ hClosed

end AnabelianGeometry.ArithmeticIsomorphisms
