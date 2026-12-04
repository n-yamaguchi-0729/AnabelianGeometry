module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.WeightFiltration.TameMarkedFiniteField

/-! # The primary compactification kernels for equivariantly matched finite-field covers -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame EtaleFundamentalGroups.Cohomology
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.WeightFiltration

section OneCurve

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme} [IsIntegral C] [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    [ConnectedSpace (Limits.pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "z" => y ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j ≫ c)
local notation "π" => tameArithmeticProjection k κ c j z
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)

private theorem geometricPrimaryEquiv_tameLift
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k))
    (s : Gal(κ/k)) (t : π₁ᵗ(c, j, z)) (ht : π t = s)
    (a : AbelianProPQuotient p (π₁ᵉᵗ(y))) :
    let A := geometricEtalePrimaryEquivOfTameArithmetic k κ c j y p hp
    A (geometricPrimaryAction k κ c j y p s a) = TwoPrimeSet.primaryConjugation p D t (A a) := by
  intro A
  obtain ⟨g, hg⟩ := tameProjection_surjective c j z t
  have hs : arithmeticFundamentalGroupHom k κ (j ≫ c) z g = s :=
    (tameArithmeticProjection_apply_projection k κ c j z g).symm.trans
      ((congrArg π hg).trans ht)
  have h := geometricEtalePrimaryEquivOfTameArithmetic_lift k κ c j y p hp g a
  dsimp only at h
  rwa [hs, hg] at h

end OneCurve

/-- The native primary Galois-equivariant isomorphism identifies the actual
compactification kernels of two finite-field curves. The points retain the
original arithmetic and coefficient projections of their generic fields. -/
theorem equivariantPrimary_compactificationKernel_of_finiteField
    (k κ : Type) [Field k] [Finite k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [IsProper c₁] [IsProper c₂] [GeometricallyIntegral c₁] [GeometricallyIntegral c₂]
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)]
    [IsIntegral (Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)]
    {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    [Algebra U₁.functionField Ω₁] [IsSepClosure U₁.functionField Ω₁]
    [Algebra U₂.functionField Ω₂] [IsSepClosure U₂.functionField Ω₂]
    [Algebra k U₁.functionField] [Algebra k Ω₁] [IsScalarTower k U₁.functionField Ω₁]
    [Algebra k U₂.functionField] [Algebra k Ω₂] [IsScalarTower k U₂.functionField Ω₂]
    [Algebra κ Ω₁] [IsScalarTower k κ Ω₁] [Algebra κ Ω₂] [IsScalarTower k κ Ω₂]
    (y₁ : Spec (.of Ω₁) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
    (y₂ : Spec (.of Ω₂) ⟶ Limits.pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))
    (hz₁ : y₁ ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁) =
      U₁.genericExtensionMorphism Ω₁)
    (hz₂ : y₂ ≫ Limits.pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂) =
      U₂.genericExtensionMorphism Ω₂)
    (hκ₁ : y₁ ≫ Limits.pullback.fst (Spec.algebraMap k κ) (j₁ ≫ c₁) = Spec.algebraMap κ Ω₁)
    (hκ₂ : y₂ ≫ Limits.pullback.fst (Spec.algebraMap k κ) (j₂ ≫ c₂) = Spec.algebraMap κ Ω₂)
    (p : ℕ) [Fact p.Prime] (hp : IsUnit (p : k))
    (E : AbelianProPQuotient p (π₁ᵉᵗ(y₁)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y₂)))
    (hE : ∀ s a, E (geometricPrimaryAction k κ c₁ j₁ y₁ p s a) =
      geometricPrimaryAction k κ c₂ j₂ y₂ p s (E a)) :
    let J₁ := coefficientModelMap (Spec.algebraMap k κ) c₁ j₁
    let J₂ := coefficientModelMap (Spec.algebraMap k κ) c₂ j₂
    ((AbelianProPQuotient.map p (fundamentalGroupHom J₁ y₁)).toMonoidHom.ker).map
      E.toMonoidHom =
        (AbelianProPQuotient.map p (fundamentalGroupHom J₂ y₂)).toMonoidHom.ker := by
  intro J₁ J₂
  let : Fintype k := Fintype.ofFinite k
  let b := Spec.algebraMap k κ
  let σ := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  let z₁ := y₁ ≫ Limits.pullback.snd b (j₁ ≫ c₁)
  let z₂ := y₂ ≫ Limits.pullback.snd b (j₂ ≫ c₂)
  let D₁ := (tameArithmeticProjection k κ c₁ j₁ z₁).toMonoidHom.ker
  let D₂ := (tameArithmeticProjection k κ c₂ j₂ z₂).toMonoidHom.ker
  let _moduleD₁ := padicCharacterModule p D₁
  let _moduleD₂ := padicCharacterModule p D₂
  let A₁ := geometricEtalePrimaryEquivOfTameArithmetic k κ c₁ j₁ y₁ p hp
  let A₂ := geometricEtalePrimaryEquivOfTameArithmetic k κ c₂ j₂ y₂ p hp
  let F := A₁.symm.trans (E.trans A₂)
  obtain ⟨t₁, ht₁, hW₁⟩ := finiteField_tame_primary_weight k κ c₁ j₁ y₁ hz₁ hκ₁ p hp
  obtain ⟨t₂, ht₂, hW₂⟩ := finiteField_tame_primary_weight k κ c₂ j₂ y₂ hz₂ hκ₂ p hp
  let s₁ := ContinuousMonoidHom.toContinuousMonoidHom (Subgroup.conjNormalContinuousMulEquiv D₁ t₁)
  let s₂ := ContinuousMonoidHom.toContinuousMonoidHom (Subgroup.conjNormalContinuousMulEquiv D₂ t₂)
  have hA (a : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) : F (A₁ a) = A₂ (E a) :=
    congrArg (fun v => A₂ (E v)) (A₁.symm_apply_apply a)
  have hF (a : AbelianProPQuotient p D₁) :
      F (AbelianProPQuotient.map p s₁ a) = AbelianProPQuotient.map p s₂ (F a) := by
    obtain ⟨d, rfl⟩ := A₁.surjective a
    have h₁ := geometricPrimaryEquiv_tameLift k κ c₁ j₁ y₁ p hp σ t₁ ht₁ d
    have h₂ := geometricPrimaryEquiv_tameLift k κ c₂ j₂ y₂ p hp σ t₂ ht₂ (E d)
    calc
      F (AbelianProPQuotient.map p s₁ (A₁ d)) =
          F (A₁ (geometricPrimaryAction k κ c₁ j₁ y₁ p σ d)) := congrArg F h₁.symm
      _ = A₂ (E (geometricPrimaryAction k κ c₁ j₁ y₁ p σ d)) := hA _
      _ = A₂ (geometricPrimaryAction k κ c₂ j₂ y₂ p σ (E d)) := congrArg A₂ (hE σ d)
      _ = AbelianProPQuotient.map p s₂ (A₂ (E d)) := h₂
      _ = AbelianProPQuotient.map p s₂ (F (A₁ d)) :=
        congrArg (AbelianProPQuotient.map p s₂) (hA d).symm
  let q₁ := AbelianProPQuotient.map p (fundamentalGroupHom J₁ y₁)
  let q₂ := AbelianProPQuotient.map p (fundamentalGroupHom J₂ y₂)
  have hcomp (a : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) : q₁ a = 1 ↔ q₂ (E a) = 1 := by
    have H := primary_frobeniusCore_annihilator_iff p F s₁ s₂ hF (Fintype.card k) (A₁ a)
    have h₂ := hW₂ (E a)
    change q₂ (E a) = 1 ↔ ∀ χ ∈ _, primaryCharacterEvaluation p (A₂ (E a)) χ = 0 at h₂
    rw [← hA] at h₂
    exact (hW₁ a).trans (H.trans h₂.symm)
  ext v
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (hcomp a).mp ha
  · intro hv
    refine ⟨E.symm v, (hcomp (E.symm v)).mpr ?_, E.apply_symm_apply v⟩
    rw [E.apply_symm_apply]
    exact hv

end AnabelianGeometry.WeightFiltration
