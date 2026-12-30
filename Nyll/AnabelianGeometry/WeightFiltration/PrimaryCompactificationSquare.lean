module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary
public import Nyll.EtaleFundamentalGroups.GaloisCategories.EquivalenceFunctoriality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps

/-! # Compactification kernels in an actual scheme isomorphism square -/

@[expose] public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open CategoryTheory AlgebraicGeometry
open EtaleFundamentalGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- The actual comparison at a specified transported geometric point. -/
def pointedFundamentalGroupEquivOfIso
    {U V : Scheme.{u}} (I : U ≅ V) {Ω : Type u} [Field Ω]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω) ⟶ V) (h : x ≫ I.hom = y) :
    π₁ᵉᵗ(x) ≃ₜ* π₁ᵉᵗ(y) := by
  subst y
  let : (FiniteEtale.pullback I.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  exact CategoryTheory.PreGaloisCategory.autEquivOfCompIsoOfEquivalence
    (FiniteEtale.pullback I.hom) (pullbackFiberIso I.hom x)

/-- The pointed equivalence evaluates by the transported original homomorphism. -/
theorem pointedFundamentalGroupEquivOfIso_apply
    {U V : Scheme.{u}} (I : U ≅ V) {Ω : Type u} [Field Ω]
    (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω) ⟶ V) (h : x ≫ I.hom = y) (g : π₁ᵉᵗ(x)) :
    pointedFundamentalGroupEquivOfIso I x y h g = pointedFundamentalGroupHom I.hom x y h g := by
  subst y
  rfl

/-- Two equal scheme morphisms induce the same map at the specified target point. -/
theorem pointedFundamentalGroupHom_eq_of_morphism_eq
    {U V : Scheme.{u}} {f g : U ⟶ V} (hfg : f = g)
    {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Ω) ⟶ V)
    (hf : x ≫ f = y) (hg : x ≫ g = y) :
    pointedFundamentalGroupHom f x y hf = pointedFundamentalGroupHom g x y hg := by
  subst g
  rfl

/-- A commuting isomorphism square identifies the two original primary
compactification kernels at the specified geometric point. -/
theorem primaryCompactificationKernel_map_eq_of_isoSquare
    {U₁ U₂ C₁ C₂ : Scheme.{u}} (i₁ : U₁ ⟶ C₁) (i₂ : U₂ ⟶ C₂)
    (I : U₁ ≅ U₂) (J : C₁ ≅ C₂) (h : i₁ ≫ J.hom = I.hom ≫ i₂)
    {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U₁)
    (p : ℕ) [Fact p.Prime] :
    let A := TwoPrimeSet.primaryCongr p (pointedFundamentalGroupEquivOfIso I x (x ≫ I.hom) rfl)
    ((AbelianProPQuotient.map p (fundamentalGroupHom i₁ x)).toMonoidHom.ker).map A.toMonoidHom =
      (AbelianProPQuotient.map p (fundamentalGroupHom i₂ (x ≫ I.hom))).toMonoidHom.ker := by
  intro A
  let y := x ≫ I.hom
  let z := y ≫ i₂
  have hz : (x ≫ i₁) ≫ J.hom = z := by
    rw [Category.assoc, h, ← Category.assoc]
  let B := TwoPrimeSet.primaryCongr p (pointedFundamentalGroupEquivOfIso J (x ≫ i₁) z hz)
  let q₁ := AbelianProPQuotient.map p (fundamentalGroupHom i₁ x)
  let q₂ := AbelianProPQuotient.map p (fundamentalGroupHom i₂ y)
  have hcomm (a : AbelianProPQuotient p (π₁ᵉᵗ(x))) : B (q₁ a) = q₂ (A a) := by
    obtain ⟨v, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(x)) a
    change B (AbelianProPQuotient.map p (fundamentalGroupHom i₁ x)
      (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) v)) =
        AbelianProPQuotient.map p (fundamentalGroupHom i₂ y)
          (A (AbelianProPQuotient.mk p (π₁ᵉᵗ(x)) v))
    rw [AbelianProPQuotient.map_apply_mk, TwoPrimeSet.primaryCongr_apply_mk,
      TwoPrimeSet.primaryCongr_apply_mk, AbelianProPQuotient.map_apply_mk]
    simp only [pointedFundamentalGroupEquivOfIso_apply]
    apply congrArg (AbelianProPQuotient.mk p (π₁ᵉᵗ(z)))
    have hmaps :
        (pointedFundamentalGroupHom J.hom (x ≫ i₁) z hz).comp
          (pointedFundamentalGroupHom i₁ x (x ≫ i₁) rfl) =
        (pointedFundamentalGroupHom i₂ y z rfl).comp
          (pointedFundamentalGroupHom I.hom x y rfl) := by
      rw [pointedFundamentalGroupHom_comp, pointedFundamentalGroupHom_comp]
      exact pointedFundamentalGroupHom_eq_of_morphism_eq h x z _ _
    exact DFunLike.congr_fun hmaps v
  ext a
  constructor
  · rintro ⟨v, hv, rfl⟩
    change q₁ v = 1 at hv
    change q₂ (A v) = 1
    rw [← hcomm, hv, map_one]
  · intro ha
    change q₂ a = 1 at ha
    refine ⟨A.symm a, ?_, A.apply_symm_apply a⟩
    change q₁ (A.symm a) = 1
    apply B.injective
    rw [hcomm, A.apply_symm_apply, ha, map_one]

end AlgebraicGeometry.FiniteEtale
