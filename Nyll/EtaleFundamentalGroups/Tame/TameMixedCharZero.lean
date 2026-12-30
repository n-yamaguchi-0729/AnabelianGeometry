/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.Topologies.MarkedEquivalenceTransport
public import Nyll.EtaleFundamentalGroups.Tame.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticMap
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr

/-!
# The actual tame mixed quotient in characteristic zero

The existing equivalence obtained by restricting to actual tame covers identifies the marked
arithmetic quotients for the unchanged set Sigma. The arithmetic projection is uniquely
characterized by its value on the original etale representatives. Thus a marked tame mixed
isomorphism supplies a marked etale mixed isomorphism; no lift of the given mixed map is
assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian.MixedAbelianProSigma

namespace EtaleFundamentalGroups.Tame

universe u

section OneCurve

variable (k κ : Type u) [Field k] [CharZero k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ U)

local notation "π" => arithmeticFundamentalGroupHom k κ (j ≫ c) x
local notation "T" => tameProjectionEquivOfCharZero c j x

/-- The arithmetic projection on actual tame covers, in characteristic zero. -/
def tameArithmeticProjectionOfCharZero : π₁ᵗ(c, j, x) →ₜ* (κ ≃ₐ[k] κ) :=
  (π).comp (ContinuousMonoidHom.ofClass (T).symm)

/-- The actual restriction to tame covers leaves every arithmetic label unchanged. -/
theorem tameArithmeticProjectionOfCharZero_projection (g : π₁ᵉᵗ(x)) :
    tameArithmeticProjectionOfCharZero k κ c j x (tameProjection c j x g) = π g := by
  change π ((T).symm (T g)) = π g
  rw [(T).symm_apply_apply]

/-- The representative formula determines the arithmetic marking uniquely. -/
theorem tameArithmeticProjectionOfCharZero_unique
    (q : π₁ᵗ(c, j, x) →ₜ* (κ ≃ₐ[k] κ))
    (hq : ∀ g, q (tameProjection c j x g) = π g) :
    q = tameArithmeticProjectionOfCharZero k κ c j x := by
  apply ContinuousMonoidHom.ext
  intro z
  obtain ⟨g, rfl⟩ := tameProjection_surjective c j x z
  exact (hq g).trans (tameArithmeticProjectionOfCharZero_projection k κ c j x g).symm

/-- The actual tame restriction identifies the original geometric kernels. -/
theorem tameArithmeticProjectionOfCharZero_kernel_map :
    (π).toMonoidHom.ker.map (T).toMonoidHom =
      (tameArithmeticProjectionOfCharZero k κ c j x).toMonoidHom.ker := by
  ext z
  constructor
  · rintro ⟨g, hg, rfl⟩
    change π ((T).symm (T g)) = 1
    rw [(T).symm_apply_apply]
    exact hg
  · intro hz
    exact ⟨(T).symm z, hz, (T).apply_symm_apply z⟩

/-- The canonical comparison of the marked mixed quotients preserves all of Sigma. -/
def tameArithmeticMixedEquivOfCharZero (sigma : Set ℕ) :
    ArithmeticQuotient sigma (π).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma
        (tameArithmeticProjectionOfCharZero k κ c j x).toMonoidHom.ker :=
  arithmeticCongr sigma _ _ T (tameArithmeticProjectionOfCharZero_kernel_map k κ c j x)

/-- Original representatives pass through the actual tame restriction. -/
theorem tameArithmeticMixedEquivOfCharZero_apply_mk (sigma : Set ℕ) (g : π₁ᵉᵗ(x)) :
    tameArithmeticMixedEquivOfCharZero k κ c j x sigma
        (arithmeticMk sigma (π).toMonoidHom.ker g) =
      arithmeticMk sigma (tameArithmeticProjectionOfCharZero k κ c j x).toMonoidHom.ker
        (tameProjection c j x g) := rfl

/-- The same canonical mixed comparison retains the original Galois marking. -/
theorem tameArithmeticMixedEquivOfCharZero_over_base (sigma : Set ℕ)
    (z : ArithmeticQuotient sigma (π).toMonoidHom.ker) :
    arithmeticProjection sigma (tameArithmeticProjectionOfCharZero k κ c j x)
        (tameArithmeticMixedEquivOfCharZero k κ c j x sigma z) =
      arithmeticProjection sigma π z :=
  arithmeticCongr_over_base sigma π (tameArithmeticProjectionOfCharZero k κ c j x) T
    (tameArithmeticProjectionOfCharZero_kernel_map k κ c j x)
    (tameArithmeticProjectionOfCharZero_projection k κ c j x) z

end OneCurve

section TwoCurves

variable (k κ : Type u) [Field k] [CharZero k] [Field κ]
  [Algebra k κ] [IsSepClosure k κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}}
  [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] [IsSepClosed Ω₁] [IsSepClosed Ω₂]
  (x₁ : Spec (.of Ω₁) ⟶ U₁) (x₂ : Spec (.of Ω₂) ⟶ U₂) (sigma : Set ℕ)

local notation "π₁" => arithmeticFundamentalGroupHom k κ (j₁ ≫ c₁) x₁
local notation "π₂" => arithmeticFundamentalGroupHom k κ (j₂ ≫ c₂) x₂
local notation "τ₁" => tameArithmeticProjectionOfCharZero k κ c₁ j₁ x₁
local notation "τ₂" => tameArithmeticProjectionOfCharZero k κ c₂ j₂ x₂
local notation "E₁" => tameArithmeticMixedEquivOfCharZero k κ c₁ j₁ x₁ sigma
local notation "E₂" => tameArithmeticMixedEquivOfCharZero k κ c₂ j₂ x₂ sigma

/-- The specified tame mixed map transports to the etale mixed map through
the original restriction equivalences, with no full-group lift as input.
The two actual tame arithmetic maps are bound once before the mixed carriers. -/
def etaleMixedEquivOfTameCharZero :
    let t₁ : π₁ᵗ(c₁, j₁, x₁) →ₜ* (κ ≃ₐ[k] κ) := τ₁
    let t₂ : π₁ᵗ(c₂, j₂, x₂) →ₜ* (κ ≃ₐ[k] κ) := τ₂
    (ArithmeticQuotient sigma (MonoidHom.ker t₁.toMonoidHom) ≃ₜ*
      ArithmeticQuotient sigma (MonoidHom.ker t₂.toMonoidHom)) →
    ArithmeticQuotient sigma (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)) ≃ₜ*
      ArithmeticQuotient sigma (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂)) := by
  intro t₁ t₂ e
  exact ContinuousMulEquiv.transportAcrossEquivs
    (A₁ := ArithmeticQuotient sigma (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁)))
    (A₂ := ArithmeticQuotient sigma (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₂)))
    (B₁ := ArithmeticQuotient sigma (MonoidHom.ker t₁.toMonoidHom))
    (B₂ := ArithmeticQuotient sigma (MonoidHom.ker t₂.toMonoidHom)) E₁ E₂ e

/-- Marked tame input gives marked etale input for the same set Sigma. -/
theorem etaleMixedEquivOfTameCharZero_over_base :
    let t₁ : π₁ᵗ(c₁, j₁, x₁) →ₜ* (κ ≃ₐ[k] κ) := τ₁
    let t₂ : π₁ᵗ(c₂, j₂, x₂) →ₜ* (κ ≃ₐ[k] κ) := τ₂
    ∀ (e : ArithmeticQuotient sigma (MonoidHom.ker t₁.toMonoidHom) ≃ₜ*
        ArithmeticQuotient sigma (MonoidHom.ker t₂.toMonoidHom))
      (_he : ∀ z : ArithmeticQuotient sigma (MonoidHom.ker t₁.toMonoidHom),
        arithmeticProjection sigma t₂ (e z) = arithmeticProjection sigma t₁ z)
      (z : ArithmeticQuotient sigma (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π₁))),
      arithmeticProjection sigma π₂
          (etaleMixedEquivOfTameCharZero k κ c₁ c₂ j₁ j₂ x₁ x₂ sigma e z) =
        arithmeticProjection sigma π₁ z := by
  intro t₁ t₂ e he z
  exact ContinuousMulEquiv.transportAcrossEquivs_over E₁ E₂ e
    (arithmeticProjection sigma π₁) (arithmeticProjection sigma π₂)
    (arithmeticProjection sigma t₁) (arithmeticProjection sigma t₂)
    (tameArithmeticMixedEquivOfCharZero_over_base k κ c₁ j₁ x₁ sigma)
    (tameArithmeticMixedEquivOfCharZero_over_base k κ c₂ j₂ x₂ sigma) he z

end TwoCurves

end EtaleFundamentalGroups.Tame
