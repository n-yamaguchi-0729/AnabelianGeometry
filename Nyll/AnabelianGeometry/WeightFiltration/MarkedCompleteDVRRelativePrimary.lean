/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.EtaleFundamentalGroups.Tame.CharacteristicPrimaryCompactification
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroupComposition
public import Nyll.EtaleFundamentalGroups.FiniteEtale.ProperHenselianFullyFaithful
public import StacksFrontier.RingTheory.Henselian.Criteria

/-! # The relative extension of characteristic-primary tame monodromy -/

@[expose] public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve CategoryTheory Limits
open CategoryTheory.PreGaloisCategory EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian

namespace AnabelianGeometry.WeightFiltration

universe u

attribute [local instance]
  FiniteEtale.finiteEtaleOverCategory FiniteEtale.finiteEtaleHasPullbacksAlong
  FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

/-- Conjugation by the path from an equality of points acts by transport. -/
theorem conjAut_transport
    {X : Scheme.{u}} {Ω : Type u} [Field Ω] {x y : Spec (.of Ω) ⟶ X}
    (e : x = y) (v : π₁ᵉᵗ(x)) : continuousConjAut (eqToIso (congrArg fiber e)) v = e ▸ v := by
  subst y
  rfl

/-- The characteristic-primary quotient of the actual tame closed open
extends across the relative open by a map from its proper compactification. -/
theorem exists_proper_relativeTameCharacteristicPrimary
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C U Uₛ : Scheme} [IsIntegral C] [IsIntegral U] [IsIntegral Uₛ]
    [IsNormalIntegral Uₛ] [IsLocallyNoetherian Uₛ]
    (c : C ⟶ Spec (.of R)) [IsProper c]
    {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField R) F]
    (M : CurveModel (IsLocalRing.ResidueField R) F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (j : Uₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (b : Uₛ ⟶ U) (i : U ⟶ C)
    (h : b ≫ i = j ≫ e.hom ≫
      Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :
    let y := Uₛ.genericExtensionMorphism (SeparableClosure Uₛ.functionField)
    ∃ r : π₁ᵉᵗ((y ≫ b) ≫ i) →ₜ* AbelianProPQuotient p (π₁ᵗ(M.toBase, j, y)),
      ∀ v : π₁ᵉᵗ(y),
        r (fundamentalGroupHom i (y ≫ b) (fundamentalGroupHom b y v)) =
          AbelianProPQuotient.mk p _ (tameProjection M.toBase j y v) := by
  intro y
  let f := Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
  let d := e.hom ≫ f
  have : (FiniteEtale.pullback f).IsEquivalence :=
    pullback_isEquivalence_closedFiber_of_isProper_of_henselianLocalRing c
  have : (FiniteEtale.pullback e.hom).IsEquivalence := by
    unfold AlgebraicGeometry.FiniteEtale.pullback
    infer_instance
  have hc : ((FiniteEtale.pullback f) ⋙ (FiniteEtale.pullback e.hom)).IsEquivalence :=
    inferInstance
  let a : (FiniteEtale.pullback f ⋙ FiniteEtale.pullback e.hom) ≅ FiniteEtale.pullback d :=
    (MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) e.hom f).symm
  have : (FiniteEtale.pullback d).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ a hc
  let eD := fundamentalGroupEquivOfPullbackEquivalence d (y ≫ j)
  let eC := tameCharacteristicPrimaryCompactificationEquiv M j p
  let z := (y ≫ j) ≫ d
  have hz₁ : (y ≫ b) ≫ i = z := by
    rw [Category.assoc, h, ← Category.assoc]
  let τ := continuousConjAut (eqToIso (congrArg fiber hz₁))
  let H := (AbelianProPQuotient.map p
    (ContinuousMonoidHom.ofClass eD.symm)).comp
      (AbelianProPQuotient.mk p (π₁ᵉᵗ(z)))
  let r := (ContinuousMonoidHom.ofClass eC.symm).comp
    (H.comp (ContinuousMonoidHom.ofClass τ))
  refine ⟨r, ?_⟩
  intro v
  let v₁ := fundamentalGroupHom i (y ≫ b) (fundamentalGroupHom b y v)
  let v₂ := fundamentalGroupHom d (y ≫ j) (fundamentalGroupHom j y v)
  let u := fundamentalGroupFactorizationConjugator b i j d
    (b ≫ i) rfl h y z hz₁ rfl
  have he : τ v₁ = MulAut.conj u v₂ := by
    rw [conjAut_transport hz₁]
    exact fundamentalGroupHom_comp_conj_of_common_composite b i j d
      (b ≫ i) rfl h y z hz₁ rfl v
  have hclass : AbelianProPQuotient.mk p (π₁ᵉᵗ(z)) (τ v₁) =
      AbelianProPQuotient.mk p (π₁ᵉᵗ(z)) v₂ := by
    rw [he]
    change AbelianProPQuotient.mk p _ (u * v₂ * u⁻¹) = _
    rw [map_mul, map_mul, map_inv, mul_comm _ (AbelianProPQuotient.mk p _ v₂),
      mul_assoc, mul_inv_cancel, mul_one]
  apply eC.injective
  change eC (eC.symm (H (τ v₁))) = _
  rw [eC.apply_symm_apply]
  change AbelianProPQuotient.map p
    (ContinuousMonoidHom.ofClass eD.symm)
      (AbelianProPQuotient.mk p (π₁ᵉᵗ(z)) (τ v₁)) =
    eC (AbelianProPQuotient.mk p _ (tameProjection M.toBase j y v))
  rw [hclass, AbelianProPQuotient.map_apply_mk,
    tameCharacteristicPrimaryCompactificationEquiv_apply_mk,
    tameCompactificationProjection_apply_projection]
  exact congrArg (AbelianProPQuotient.mk p _)
    (eD.symm_apply_apply (fundamentalGroupHom j y v))

/-- The characteristic-primary quotient of the actual tame closed open
extends across the relative open using its proper compactification. -/
theorem exists_relativeTameCharacteristicPrimary
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsAlgClosed (IsLocalRing.ResidueField R)]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p]
    {C U Uₛ : Scheme} [IsIntegral C] [IsIntegral U] [IsIntegral Uₛ]
    [IsNormalIntegral Uₛ] [IsLocallyNoetherian Uₛ]
    (c : C ⟶ Spec (.of R)) [IsProper c]
    {F : Type} [Field F] [Algebra (IsLocalRing.ResidueField R) F]
    (M : CurveModel (IsLocalRing.ResidueField R) F) [IsNormalIntegral M.C]
    (e : M.C ≅ Limits.pullback c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (j : Uₛ ⟶ M.C) [IsOpenImmersion j] [QuasiCompact j] [QuasiSeparated j]
    (b : Uₛ ⟶ U) (i : U ⟶ C)
    (h : b ≫ i = j ≫ e.hom ≫
      Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) :
    let y := Uₛ.genericExtensionMorphism (SeparableClosure Uₛ.functionField)
    ∃ r : π₁ᵉᵗ(y ≫ b) →ₜ* AbelianProPQuotient p (π₁ᵗ(M.toBase, j, y)),
      ∀ v : π₁ᵉᵗ(y), r (fundamentalGroupHom b y v) =
        AbelianProPQuotient.mk p _ (tameProjection M.toBase j y v) := by
  intro y
  obtain ⟨r, hr⟩ := exists_proper_relativeTameCharacteristicPrimary p c M e j b i h
  exact ⟨r.comp (fundamentalGroupHom i (y ≫ b)), hr⟩

end AnabelianGeometry.WeightFiltration
