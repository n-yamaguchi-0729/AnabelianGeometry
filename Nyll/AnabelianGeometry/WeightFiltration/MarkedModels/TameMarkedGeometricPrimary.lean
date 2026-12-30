module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameMarkedGeometricMixed
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary

/-! # The geometric primary isomorphism induced by the original tame marking -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory CategoryTheory.Limits
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.Abelian ProCGroups.ProC
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

section OneCurve

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U] [CompactSpace U] [QuasiSeparatedSpace U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    [ConnectedSpace (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j ≫ c))
    (p : ℕ) [Fact p.Prime]

local notation "z" => y ≫ pullback.snd (Spec.algebraMap k κ) (j ≫ c)
local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) z
local notation "πt" => tameArithmeticProjection k κ c j z
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)
local notation "Dt" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom πt)
local notation "A" => geometricFundamentalGroupKernelEquiv k κ U (j ≫ c) y
local notation "Aₚ" => TwoPrimeSet.primaryCongr p A

/-- The arithmetic Galois action on the actual geometric primary group. -/
def geometricPrimaryAction (s : Gal(κ/k)) :
    AbelianProPQuotient p (π₁ᵉᵗ(y)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y)) :=
  residualQuotientContinuousMulEquiv (FiniteGroupClass.pGroup_hereditary p)
    (geometricAbelianGaloisContinuousAut k κ U (j ≫ c) y s)

omit [IsIntegral C] [IsIntegral U] [SmoothOfRelativeDimension 1 c] [IsOpenImmersion j] in
private theorem geometricPrimaryAction_lift
    (g : π₁ᵉᵗ(z)) (a : AbelianProPQuotient p (π₁ᵉᵗ(y))) :
    Aₚ (geometricPrimaryAction k κ c j y p (π g) a) =
      TwoPrimeSet.primaryConjugation p D g (Aₚ a) := by
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(y)) a
  let n := Subgroup.conjNormalContinuousMulEquiv D g (A d)
  let w := (A).symm n
  have hw : A w = n := (A).apply_symm_apply n
  have h := geometricAbelianGaloisAction_mk_of_conjugate k κ U (j ≫ c) y g d w
    (congrArg Subtype.val hw)
  have hprimary : geometricPrimaryAction k κ c j y p (π g)
      (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d) =
      AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) w :=
    congrArg (QuotientGroup.mk' (proCResidualCore (FiniteGroupClass.pGroup p)
      (TopologicalAbelianization (π₁ᵉᵗ(y))))) h
  rw [hprimary, TwoPrimeSet.primaryCongr_apply_mk, TwoPrimeSet.primaryCongr_apply_mk,
    TwoPrimeSet.primaryConjugation_apply_mk, hw]

/-- Comparison of the actual geometric primary group with the primary group
of the native tame arithmetic kernel. -/
def geometricEtalePrimaryEquivOfTameArithmetic (hp : IsUnit (p : k)) :
    AbelianProPQuotient p (π₁ᵉᵗ(y)) ≃ₜ* AbelianProPQuotient p Dt :=
  (Aₚ).trans (tameArithmeticGeometricPrimaryEquiv k κ c j z p hp)

/-- The geometric primary comparison sends each original representative
through the original geometric-to-tame map. -/
theorem geometricEtalePrimaryEquivOfTameArithmetic_apply_mk
    (hp : IsUnit (p : k)) (d : π₁ᵉᵗ(y)) :
    geometricEtalePrimaryEquivOfTameArithmetic k κ c j y p hp
      (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d) =
        AbelianProPQuotient.mk p Dt (geometricTameArithmeticProjection k κ c j y d) := by
  change tameArithmeticGeometricPrimaryEquiv k κ c j z p hp
    (Aₚ (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d)) = _
  rw [TwoPrimeSet.primaryCongr_apply_mk, tameArithmeticGeometricPrimaryEquiv_apply_mk]
  rfl

/-- The native tame comparison respects conjugation by the image of the
specified original arithmetic lift. -/
theorem geometricEtalePrimaryEquivOfTameArithmetic_lift
    (hp : IsUnit (p : k)) (g : π₁ᵉᵗ(z)) (a : AbelianProPQuotient p (π₁ᵉᵗ(y))) :
    let E := geometricEtalePrimaryEquivOfTameArithmetic k κ c j y p hp
    E (geometricPrimaryAction k κ c j y p (π g) a) =
      TwoPrimeSet.primaryConjugation p Dt (tameProjection c j z g) (E a) := by
  intro E
  change tameArithmeticGeometricPrimaryEquiv k κ c j z p hp
      (Aₚ (geometricPrimaryAction k κ c j y p (π g) a)) = _
  rw [geometricPrimaryAction_lift]
  exact tameArithmeticGeometricPrimaryEquiv_conjugation k κ c j z p hp g (Aₚ a)

/-- Two native arithmetic lifts of the same Galois element act identically
on the primary abelianization of the actual geometric kernel. -/
theorem tameArithmeticPrimary_conjugation_of_same_projection
    (hp : IsUnit (p : k)) (t t' : π₁ᵗ(c, j, z)) (h : πt t = πt t')
    (a : AbelianProPQuotient p Dt) :
    TwoPrimeSet.primaryConjugation p Dt t a = TwoPrimeSet.primaryConjugation p Dt t' a := by
  obtain ⟨g, hg⟩ := tameProjection_surjective c j z t
  obtain ⟨g', hg'⟩ := tameProjection_surjective c j z t'
  have hh : π g = π g' := by
    rw [← tameArithmeticProjection_apply_projection k κ c j z,
      ← tameArithmeticProjection_apply_projection k κ c j z, hg, hg']
    exact h
  let E := geometricEtalePrimaryEquivOfTameArithmetic k κ c j y p hp
  obtain ⟨v, rfl⟩ := E.surjective a
  have h₁ := geometricEtalePrimaryEquivOfTameArithmetic_lift k κ c j y p hp g v
  have h₂ := geometricEtalePrimaryEquivOfTameArithmetic_lift k κ c j y p hp g' v
  dsimp only at h₁ h₂
  rw [hg, hh] at h₁
  rw [hg'] at h₂
  exact h₁.symm.trans h₂

end OneCurve

section TwoCurves

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C₁ C₂ U₁ U₂ : Scheme.{u}} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
    [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
    (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
    (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [ConnectedSpace (pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)]
    [ConnectedSpace (pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)]
    {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
    (y₁ : Spec (.of Ω₁) ⟶ pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
    (y₂ : Spec (.of Ω₂) ⟶ pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))

local notation "z₁" => y₁ ≫ pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁)
local notation "z₂" => y₂ ≫ pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂)
local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) z₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) z₂

/-- The primary component of the original geometric abelianization is
identified equivariantly by the specified original tame arithmetic marking. -/
theorem exists_geometricPrimaryEquiv_of_tameMarked
    (sigma sigma' : Set ℕ) (p : ℕ) [Fact p.Prime] (hp : p ∈ sigma') (hpk : IsUnit (p : k)) :
    let πt₁ := tameArithmeticProjection k κ c₁ j₁ z₁
    let πt₂ := tameArithmeticProjection k κ c₂ j₂ z₂
    ∀ (e : TwoPrimeSet.ArithmeticQuotient sigma sigma' πt₁.toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' πt₂.toMonoidHom.ker)
      (_he : ∀ a, TwoPrimeSet.arithmeticProjection sigma sigma' πt₂ (e a) =
        TwoPrimeSet.arithmeticProjection sigma sigma' πt₁ a),
      ∃ E : AbelianProPQuotient p (π₁ᵉᵗ(y₁)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y₂)),
        ∀ s a, E (geometricPrimaryAction k κ c₁ j₁ y₁ p s a) =
          geometricPrimaryAction k κ c₂ j₂ y₂ p s (E a) := by
  intro πt₁ πt₂ e he
  let A₁ := geometricEtalePrimaryEquivOfTameArithmetic k κ c₁ j₁ y₁ p hpk
  let A₂ := geometricEtalePrimaryEquivOfTameArithmetic k κ c₂ j₂ y₂ p hpk
  let F := TwoPrimeSet.primaryGeometricEquivOfMarked sigma sigma' p hp πt₁ πt₂ e he
  let E := A₁.trans (F.trans A₂.symm)
  refine ⟨E, fun s a => ?_⟩
  obtain ⟨g₁, hg₁⟩ := (arithmetic_exactSequence_of_isSepClosure k κ U₁ (j₁ ≫ c₁) y₁).2.1 s
  let t₁ := tameProjection c₁ j₁ z₁ g₁
  let q₁ := TwoPrimeSet.arithmeticMk sigma sigma' πt₁.toMonoidHom.ker
  let q₂ := TwoPrimeSet.arithmeticMk sigma sigma' πt₂.toMonoidHom.ker
  obtain ⟨t₂, ht₂⟩ := TwoPrimeSet.arithmeticMk_surjective sigma sigma' πt₂.toMonoidHom.ker
    (e (q₁ t₁))
  obtain ⟨g₂, hg₂⟩ := tameProjection_surjective c₂ j₂ z₂ t₂
  have hq₁ : TwoPrimeSet.arithmeticProjection sigma sigma' πt₁ (q₁ t₁) = s :=
    (tameArithmeticProjection_apply_projection k κ c₁ j₁ z₁ g₁).trans hg₁
  have hs₂ : π₂ g₂ = s := by
    rw [← tameArithmeticProjection_apply_projection k κ c₂ j₂ z₂, hg₂]
    change TwoPrimeSet.arithmeticProjection sigma sigma' πt₂ (q₂ t₂) = s
    rw [ht₂, he, hq₁]
  have h₁ := geometricEtalePrimaryEquivOfTameArithmetic_lift k κ c₁ j₁ y₁ p hpk g₁ a
  have h₂ := geometricEtalePrimaryEquivOfTameArithmetic_lift k κ c₂ j₂ y₂ p hpk g₂ (E a)
  change A₁ (geometricPrimaryAction k κ c₁ j₁ y₁ p (π₁ g₁) a) = _ at h₁
  change A₂ (geometricPrimaryAction k κ c₂ j₂ y₂ p (π₂ g₂) (E a)) = _ at h₂
  rw [hg₁] at h₁
  rw [hs₂, hg₂] at h₂
  apply A₂.injective
  calc
    A₂ (E (geometricPrimaryAction k κ c₁ j₁ y₁ p s a)) =
        F (A₁ (geometricPrimaryAction k κ c₁ j₁ y₁ p s a)) := A₂.apply_symm_apply _
    _ = TwoPrimeSet.primaryConjugation p πt₂.toMonoidHom.ker t₂ (F (A₁ a)) :=
      (congrArg F h₁).trans (TwoPrimeSet.primaryGeometricEquivOfMarked_conjugation
        sigma sigma' p hp πt₁ πt₂ e he t₁ t₂ ht₂.symm (A₁ a))
    _ = A₂ (geometricPrimaryAction k κ c₂ j₂ y₂ p s (E a)) := by
      rw [h₂]
      exact congrArg (TwoPrimeSet.primaryConjugation p πt₂.toMonoidHom.ker t₂)
        (A₂.apply_symm_apply _).symm

end TwoCurves

end EtaleFundamentalGroups.Tame
