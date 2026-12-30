/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticSurjective
public import Nyll.ProCGroups.Abelian.ArithmeticMixedCongr
public import Nyll.ProCGroups.Abelian.SigmaMixedQuotient
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # Repointing the marked étale mixed isomorphism at both generic points -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory
open CategoryTheory.PreGaloisCategory ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u v

/-- The mixed comparison attached to an arithmetic path keeps the actual
representative map available on both sides of a projection square. -/
def OverQuotientEquiv.mixedPath
    {P Q : Type u} {Γ : Type v}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group Γ] [TopologicalSpace Γ]
    (sigma : Set ℕ) (p : P →ₜ* Γ) (q : Q →ₜ* Γ)
    [CompactSpace p.toMonoidHom.ker] [CompactSpace q.toMonoidHom.ker]
    (e : OverQuotientEquiv p.toMonoidHom q.toMonoidHom) :
    OverQuotientEquiv (arithmeticProjection sigma p).toMonoidHom
      (arithmeticProjection sigma q).toMonoidHom := by
  have h : p.ker = q.ker.comap e.val.toMulEquiv.toMonoidHom := by
    ext z
    change p z = 1 ↔ q (e.val z) = 1
    have hz : q (e.val z) = p z := e.property z
    exact Iff.of_eq (congrArg (· = 1) hz.symm)
  have hK : p.ker.map e.val.toMulEquiv.toMonoidHom = q.ker := by
    rw [h, Subgroup.map_comap_eq_self_of_surjective e.val.surjective]
  exact ⟨arithmeticCongr sigma p.ker q.ker e.val hK,
    arithmeticCongr_over_base sigma p q e.val hK e.property⟩

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
  {X : Scheme.{u}} [IsIntegral X]
  (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

local notation "π₁" => arithmeticFundamentalGroupHom k κ f x
local notation "η₁" => X.genericExtensionMorphism (SeparableClosure X.functionField)
local notation "a₁" => arithmeticFundamentalGroupHom k κ f η₁

/-- A choice of étale path to the actual generic point preserving arithmetic labels. -/
def etaleToGenericOverEquiv : OverQuotientEquiv (π₁).toMonoidHom (a₁).toMonoidHom := by
  let h := exists_arithmetic_preserving_fiberIso k κ f x η₁
  exact ⟨continuousConjAut h.choose, h.choose_spec⟩

variable {Y : Scheme.{u}} [IsIntegral Y]
  (g : Y ⟶ Spec (.of k)) [GeometricallyConnected g]
  {Λ : Type u} [Field Λ] [IsSepClosed Λ] (y : Spec (.of Λ) ⟶ Y)

local notation "π₂" => arithmeticFundamentalGroupHom k κ g y
local notation "η₂" => Y.genericExtensionMorphism (SeparableClosure Y.functionField)
local notation "a₂" => arithmeticFundamentalGroupHom k κ g η₂

/-- Transport an arbitrary marked étale mixed equivalence to the geometric
generic points by arithmetic-preserving paths on the two original schemes. -/
def genericEtaleMixedTransport
    (sigma : Set ℕ)
    (e : ArithmeticQuotient sigma (π₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma (π₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma π₂ (e z) = arithmeticProjection sigma π₁ z) :
    OverQuotientEquiv (arithmeticProjection sigma a₁).toMonoidHom
      (arithmeticProjection sigma a₂).toMonoidHom := by
  let A := (etaleToGenericOverEquiv k κ f x).mixedPath sigma π₁ a₁
  let B := (etaleToGenericOverEquiv k κ g y).mixedPath sigma π₂ a₂
  let E : OverQuotientEquiv (arithmeticProjection sigma π₁).toMonoidHom
      (arithmeticProjection sigma π₂).toMonoidHom := ⟨e, he⟩
  exact A.symm.trans (E.trans B)

end AnabelianGeometry.ArithmeticIsomorphisms
