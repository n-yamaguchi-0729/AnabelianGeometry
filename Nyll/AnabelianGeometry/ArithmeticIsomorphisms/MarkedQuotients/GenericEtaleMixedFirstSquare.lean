/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.GenericEtaleMixedTransport
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstMap
public import Nyll.ProCGroups.Abelian.ArithmeticMixedFirstSquare
public import Nyll.ProCGroups.Abelian.IntrinsicFirstQuotient
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # The first square for arithmetic-preserving paths to the geometric generic points -/

public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  {X : Scheme.{u}} [IsIntegral X]
  (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f x
local notation "η₁" => X.genericExtensionMorphism (SeparableClosure X.functionField)
local notation "a₁" => arithmeticFundamentalGroupHom k κ f η₁

variable {Y : Scheme.{u}} [IsIntegral Y]
  (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
  {Λ : Type u} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ Y)

local notation "π₂" => arithmeticFundamentalGroupHom k κ g y
local notation "η₂" => Y.genericExtensionMorphism (SeparableClosure Y.functionField)
local notation "a₂" => arithmeticFundamentalGroupHom k κ g η₂

/-- Repointing by the two specified paths commutes with passing to the
first arithmetic quotients of a marked mixed isomorphism. -/
theorem genericEtaleMixedTransport_firstSquare
    (sigma : Set ℕ)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    let A := genericEtaleMixedTransport k κ f x g y sigma e he
    let L := etaleToGenericOverEquiv k κ f x
    let R := etaleToGenericOverEquiv k κ g y
    let l : π₁ᵉᵗ(x) →ₜ* π₁ᵉᵗ(η₁) := ContinuousMonoidHom.ofClass L.val
    let r : π₁ᵉᵗ(y) →ₜ* π₁ᵉᵗ(η₂) := ContinuousMonoidHom.ofClass R.val
    ∀ z, firstEquivOfMarked sigma a₁ a₂ A.val A.property
        (firstMapOverBase π₁ a₁ l L.property z) =
      firstMapOverBase π₂ a₂ r R.property (firstEquivOfMarked sigma π₁ π₂ e he z) := by
  intro A L R l r
  let L' := L.mixedPath sigma π₁ a₁
  let R' := R.mixedPath sigma π₂ a₂
  have hL (z) : L'.val z =
      arithmeticMap sigma π₁ a₁ l (ContinuousMonoidHom.id Gal(κ/k)) L.property z := by
    obtain ⟨g₀, rfl⟩ :=
      QuotientGroup.mk'_surjective (arithmeticKernel sigma (π₁).toMonoidHom.ker) z
    rfl
  have hR (z) : R'.val z =
      arithmeticMap sigma π₂ a₂ r (ContinuousMonoidHom.id Gal(κ/k)) R.property z := by
    obtain ⟨g₀, rfl⟩ :=
      QuotientGroup.mk'_surjective (arithmeticKernel sigma (π₂).toMonoidHom.ker) z
    rfl
  apply firstEquivOfMarked_commutes_arithmeticMap
    sigma π₁ π₂ a₁ a₂ l r L.property R.property e he A.val A.property
  intro z
  rw [← hL, ← hR]
  exact congrArg (fun a => R'.val (e a)) (L'.val.symm_apply_apply z)

end AnabelianGeometry.ArithmeticIsomorphisms
