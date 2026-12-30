module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ProCGroups.GroupTheory.ArithmeticCoverActionCorrection
public import Nyll.AnabelianGeometry.WeightFiltration.GeometricPrimaryFunctoriality
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TwoPrimeSetArithmeticPrimary

/-! # Strict primary coefficient actions on matched arithmetic cover models -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits EtaleFundamentalGroups
open ProCGroups ProCGroups.Abelian ProCGroups.ProC ProCGroups.Abelian.MixedAbelianProSigma

namespace AlgebraicGeometry.FiniteEtale

universe u

section OneCover

variable (K κ : Type u) [Field K] [Field κ] [Algebra K κ] [IsSepClosure K κ]
  {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  (f : X ⟶ Spec (.of K))
  [ConnectedSpace (Limits.pullback (Spec.algebraMap K κ) f : Scheme)]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap K κ) f)
  (p : ℕ) [Fact p.Prime]

local notation "π" => arithmeticFundamentalGroupHom K κ f
  (y ≫ Limits.pullback.snd (Spec.algebraMap K κ) f)
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (arithmeticFundamentalGroupHom K κ f (y ≫ Limits.pullback.snd (Spec.algebraMap K κ) f)))

/-- The geometric primary group identifies with that of the actual arithmetic kernel. -/
def geometricPrimaryArithmeticKernelEquiv :
    AbelianProPQuotient p (π₁ᵉᵗ(y)) ≃ₜ* AbelianProPQuotient p D :=
  TwoPrimeSet.primaryCongr p (geometricFundamentalGroupKernelEquiv K κ X f y)

/-- The actual geometric primary action is conjugation by an arithmetic lift. -/
theorem geometricPrimaryArithmeticKernelEquiv_lift
    (g : π₁ᵉᵗ(y ≫ Limits.pullback.snd (Spec.algebraMap K κ) f))
    (a : AbelianProPQuotient p (π₁ᵉᵗ(y))) :
    geometricPrimaryArithmeticKernelEquiv K κ f y p
        (geometricPrimaryGaloisAut K κ f y p (π g) a) =
      TwoPrimeSet.primaryConjugation p D g (geometricPrimaryArithmeticKernelEquiv K κ f y p a) := by
  obtain ⟨d, rfl⟩ := AbelianProPQuotient.surjective_mk p (π₁ᵉᵗ(y)) a
  let A := geometricFundamentalGroupKernelEquiv K κ X f y
  let n := Subgroup.conjNormalContinuousMulEquiv D g (A d)
  let v := A.symm n
  have hv : A v = n := A.apply_symm_apply n
  have hs := geometricPrimaryGaloisAut_mk_of_conjugate K κ f y p g d v (congrArg Subtype.val hv)
  change TwoPrimeSet.primaryCongr p A
      (geometricPrimaryGaloisAut K κ f y p (π g) (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d)) =
    TwoPrimeSet.primaryConjugation p D g
      (TwoPrimeSet.primaryCongr p A (AbelianProPQuotient.mk p (π₁ᵉᵗ(y)) d))
  rw [hs, TwoPrimeSet.primaryCongr_apply_mk, TwoPrimeSet.primaryCongr_apply_mk,
    TwoPrimeSet.primaryConjugation_apply_mk, hv]

/-- The primary Galois automorphisms form the action of the actual coefficient group. -/
def geometricPrimaryGaloisActionHom : Gal(κ/K) →* MulAut (AbelianProPQuotient p (π₁ᵉᵗ(y))) where
  toFun s := (geometricPrimaryGaloisAut K κ f y p s).toMulEquiv
  map_one' := by
    apply MulEquiv.ext
    intro a
    let N := proCResidualCore (FiniteGroupClass.pGroup p) (TopologicalAbelianization (π₁ᵉᵗ(y)))
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
    change QuotientGroup.mk' N (geometricAbelianGaloisAction K κ X f y 1 x) =
      QuotientGroup.mk' N x
    exact congrArg (fun e : MulAut (TopologicalAbelianization (π₁ᵉᵗ(y))) =>
      QuotientGroup.mk' N (e x)) (map_one (geometricAbelianGaloisAction K κ X f y))
  map_mul' s t := by
    apply MulEquiv.ext
    intro a
    exact geometricPrimaryGaloisAut_mul K κ f y p s t a

end OneCover

section MatchedCovers

variable (K κ : Type u) [Field K] [Field κ] [Algebra K κ] [IsSepClosure K κ]
  {X₁ X₂ : Scheme.{u}} [CompactSpace X₁] [QuasiSeparatedSpace X₁]
  [CompactSpace X₂] [QuasiSeparatedSpace X₂]
  (f₁ : X₁ ⟶ Spec (.of K)) (f₂ : X₂ ⟶ Spec (.of K))
  [ConnectedSpace (Limits.pullback (Spec.algebraMap K κ) f₁ : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap K κ) f₂ : Scheme)]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (y₁ : Spec (.of Ω₁) ⟶ Limits.pullback (Spec.algebraMap K κ) f₁)
  (y₂ : Spec (.of Ω₂) ⟶ Limits.pullback (Spec.algebraMap K κ) f₂)
  (p : ℕ) [Fact p.Prime]
  (E₀ : AbelianProPQuotient p (arithmeticFundamentalGroupHom K κ f₁
    (y₁ ≫ Limits.pullback.snd (Spec.algebraMap K κ) f₁)).toMonoidHom.ker ≃ₜ*
    AbelianProPQuotient p (arithmeticFundamentalGroupHom K κ f₂
      (y₂ ≫ Limits.pullback.snd (Spec.algebraMap K κ) f₂)).toMonoidHom.ker)

local notation "P₁" => π₁ᵉᵗ(y₁ ≫ Limits.pullback.snd (Spec.algebraMap K κ) f₁)
local notation "P₂" => π₁ᵉᵗ(y₂ ≫ Limits.pullback.snd (Spec.algebraMap K κ) f₂)
local notation "π₁" => arithmeticFundamentalGroupHom K κ f₁
  (y₁ ≫ Limits.pullback.snd (Spec.algebraMap K κ) f₁)
local notation "π₂" => arithmeticFundamentalGroupHom K κ f₂
  (y₂ ≫ Limits.pullback.snd (Spec.algebraMap K κ) f₂)
local notation "D₁" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (arithmeticFundamentalGroupHom K κ f₁ (y₁ ≫ Limits.pullback.snd (Spec.algebraMap K κ) f₁)))
local notation "D₂" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (arithmeticFundamentalGroupHom K κ f₂ (y₂ ≫ Limits.pullback.snd (Spec.algebraMap K κ) f₂)))
local notation "A₁" => geometricPrimaryArithmeticKernelEquiv K κ f₁ y₁ p
local notation "A₂" => geometricPrimaryArithmeticKernelEquiv K κ f₂ y₂ p
local notation "ρ₁" => geometricPrimaryGaloisAut K κ f₁ y₁ p
local notation "ρ₂" => geometricPrimaryGaloisAut K κ f₂ y₂ p

/-- The given comparison of arithmetic kernels gives the comparison of scheme geometric groups. -/
def matchedCoverPrimaryEquivRaw :
    AbelianProPQuotient p (π₁ᵉᵗ(y₁)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y₂)) :=
  (A₁).trans (E₀.trans (A₂).symm)

variable (δ : Gal(κ/K))

local notation "F" => matchedCoverPrimaryEquivRaw K κ f₁ f₂ y₁ y₂ p E₀

/-- The uncorrected comparison acts as the given map in arithmetic kernel coordinates. -/
theorem matchedCoverPrimaryEquivRaw_kernel (a : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) :
    A₂ (F a) = E₀ (A₁ a) := (A₂).apply_symm_apply _

/-- Correct the target by the actual Galois action of the inverse label conjugator. -/
def matchedCoverPrimaryEquiv :
    AbelianProPQuotient p (π₁ᵉᵗ(y₁)) ≃ₜ* AbelianProPQuotient p (π₁ᵉᵗ(y₂)) :=
  (F).trans (ρ₂ δ⁻¹)

/-- The corrected comparison is the explicitly specified target Galois action. -/
theorem matchedCoverPrimaryEquiv_apply (a : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) :
    matchedCoverPrimaryEquiv K κ f₁ f₂ y₁ y₂ p E₀ δ a = ρ₂ δ⁻¹ (F a) := rfl

/-- In target kernel coordinates, any arithmetic lift of the inverse label conjugator
computes the target correction. -/
theorem matchedCoverPrimaryEquiv_apply_of_target_lift
    (b : P₂) (hb : π₂ b = δ⁻¹) (a : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) :
    A₂ (matchedCoverPrimaryEquiv K κ f₁ f₂ y₁ y₂ p E₀ δ a) =
      TwoPrimeSet.primaryConjugation p D₂ b (E₀ (A₁ a)) := by
  have h := geometricPrimaryArithmeticKernelEquiv_lift K κ f₂ y₂ p b (F a)
  rw [hb] at h
  change A₂ (ρ₂ δ⁻¹ (F a)) = _
  rw [h]
  exact congrArg (TwoPrimeSet.primaryConjugation p D₂ b) ((A₂).apply_symm_apply _)

/-- Conjugation by corresponding lifts with labels related by the fixed inner
automorphism gives strict equivariance after the explicit target correction. -/
theorem matchedCoverPrimaryEquiv_equivariant
    (h : ∀ g : P₁, ∃ b : P₂, π₂ b = δ * π₁ g * δ⁻¹ ∧
      ∀ a : AbelianProPQuotient p D₁,
        E₀ (TwoPrimeSet.primaryConjugation p D₁ g a) =
          TwoPrimeSet.primaryConjugation p D₂ b (E₀ a))
    (s : Gal(κ/K)) (a : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) :
    matchedCoverPrimaryEquiv K κ f₁ f₂ y₁ y₂ p E₀ δ (ρ₁ s a) =
      ρ₂ s (matchedCoverPrimaryEquiv K κ f₁ f₂ y₁ y₂ p E₀ δ a) := by
  have htwist (σ : Gal(κ/K)) (v : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) :
      F (ρ₁ σ v) = ρ₂ (δ * σ * δ⁻¹) (F v) := by
    obtain ⟨g, hg⟩ := (arithmetic_exactSequence_of_isSepClosure K κ X₁ f₁ y₁).2.1 σ
    obtain ⟨b, hb, heq⟩ := h g
    rw [hg] at hb
    have ha₁ := geometricPrimaryArithmeticKernelEquiv_lift K κ f₁ y₁ p g v
    have ha₂ := geometricPrimaryArithmeticKernelEquiv_lift K κ f₂ y₂ p b (F v)
    rw [hg] at ha₁
    rw [hb] at ha₂
    apply (A₂).injective
    calc
      A₂ (F (ρ₁ σ v)) = E₀ (A₁ (ρ₁ σ v)) := (A₂).apply_symm_apply _
      _ = E₀ (TwoPrimeSet.primaryConjugation p D₁ g (A₁ v)) := congrArg E₀ ha₁
      _ = TwoPrimeSet.primaryConjugation p D₂ b (E₀ (A₁ v)) := heq (A₁ v)
      _ = TwoPrimeSet.primaryConjugation p D₂ b (A₂ (F v)) :=
        congrArg (TwoPrimeSet.primaryConjugation p D₂ b) ((A₂).apply_symm_apply _).symm
      _ = A₂ (ρ₂ (δ * σ * δ⁻¹) (F v)) := ha₂.symm
  let α := geometricPrimaryGaloisActionHom K κ f₁ y₁ p
  let β := geometricPrimaryGaloisActionHom K κ f₂ y₂ p
  obtain ⟨J, hJ, hJact⟩ := exists_equivariantContinuousMulEquiv_of_conjugate_labels α β F δ
    (ρ₂ δ).continuous_toFun (ρ₂ δ⁻¹).continuous_toFun htwist
  change β δ⁻¹ (F (α s a)) = β s (β δ⁻¹ (F a))
  rw [← hJ, ← hJ]
  exact hJact s a

/-- The corrected comparison preserves deck maps when the computed target correction
commutes with the target deck map. -/
theorem matchedCoverPrimaryEquiv_deck
    (d₁ : AbelianProPQuotient p (π₁ᵉᵗ(y₁)) → AbelianProPQuotient p (π₁ᵉᵗ(y₁)))
    (d₂ : AbelianProPQuotient p (π₁ᵉᵗ(y₂)) → AbelianProPQuotient p (π₁ᵉᵗ(y₂)))
    (h₀ : ∀ a, F (d₁ a) = d₂ (F a)) (hδ : Function.Commute (ρ₂ δ⁻¹) d₂)
    (a : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) :
    matchedCoverPrimaryEquiv K κ f₁ f₂ y₁ y₂ p E₀ δ (d₁ a) =
      d₂ (matchedCoverPrimaryEquiv K κ f₁ f₂ y₁ y₂ p E₀ δ a) := by
  change ρ₂ δ⁻¹ (F (d₁ a)) = d₂ (ρ₂ δ⁻¹ (F a))
  rw [h₀]
  exact hδ (F a)

/-- Deck equivariance can be verified by the commutation of the corresponding actions on the
actual target arithmetic kernel. -/
theorem matchedCoverPrimaryEquiv_deck_of_target_lift
    (d₁ : AbelianProPQuotient p (π₁ᵉᵗ(y₁)) → AbelianProPQuotient p (π₁ᵉᵗ(y₁)))
    (d₂ : AbelianProPQuotient p (π₁ᵉᵗ(y₂)) → AbelianProPQuotient p (π₁ᵉᵗ(y₂)))
    (t₂ : AbelianProPQuotient p D₂ → AbelianProPQuotient p D₂)
    (h₀ : ∀ a, F (d₁ a) = d₂ (F a)) (h₂ : ∀ a, A₂ (d₂ a) = t₂ (A₂ a))
    (b : P₂) (hb : π₂ b = δ⁻¹)
    (hc : Function.Commute (TwoPrimeSet.primaryConjugation p D₂ b) t₂)
    (a : AbelianProPQuotient p (π₁ᵉᵗ(y₁))) :
    matchedCoverPrimaryEquiv K κ f₁ f₂ y₁ y₂ p E₀ δ (d₁ a) =
      d₂ (matchedCoverPrimaryEquiv K κ f₁ f₂ y₁ y₂ p E₀ δ a) := by
  apply matchedCoverPrimaryEquiv_deck K κ f₁ f₂ y₁ y₂ p E₀ δ d₁ d₂ h₀ _ a
  intro x
  apply (A₂).injective
  have h (v : AbelianProPQuotient p (π₁ᵉᵗ(y₂))) :
      A₂ (ρ₂ δ⁻¹ v) = TwoPrimeSet.primaryConjugation p D₂ b (A₂ v) := by
    rw [← hb]
    exact geometricPrimaryArithmeticKernelEquiv_lift K κ f₂ y₂ p b v
  rw [h, h₂, h₂, h]
  exact hc (A₂ x)

end MatchedCovers

end AlgebraicGeometry.FiniteEtale
