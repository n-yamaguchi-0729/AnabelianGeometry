/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.Abelian.FirstQuotientGeometricKernel
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso

/-!
# Geometric abelianization recovered from marked mixed quotients

The arithmetic marking recovers the full first geometric quotient. Its kernel
is the full topological abelianization of the actual geometric fundamental
group. Arithmetic-preserving fibre comparisons allow independent original
and geometric base points, without assuming a full-group isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

/-- Compare the actual geometric abelianization with the original arithmetic
kernel at any specified base point, using a corrected comparison of fibres. -/
def geometricAbelianizationEquivArithmeticKernel
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k)) [GeometricallyConnected f]
    [ConnectedSpace (pullback (Spec.algebraMap k κ) f : Scheme)]
    {Ω Ωg : Type u} [Field Ω] [Field Ωg] [IsSepClosed Ω] [IsSepClosed Ωg]
    (x : Spec (.of Ω) ⟶ X)
    (y : Spec (.of Ωg) ⟶ pullback (Spec.algebraMap k κ) f) :
    TopologicalAbelianization (π₁ᵉᵗ(y)) ≃ₜ*
      TopologicalAbelianization (arithmeticFundamentalGroupHom k κ f x).toMonoidHom.ker := by
  let h := exists_arithmetic_preserving_fiberIso k κ f
    (y ≫ pullback.snd (Spec.algebraMap k κ) f) x
  let t := Classical.choose h
  have ht := Classical.choose_spec h
  let E := ProCGroups.kernelContinuousMulEquiv
    (CategoryTheory.PreGaloisCategory.continuousConjAut t)
    (arithmeticFundamentalGroupHom k κ f
      (y ≫ pullback.snd (Spec.algebraMap k κ) f)).toMonoidHom
    (arithmeticFundamentalGroupHom k κ f x).toMonoidHom ht
  exact TopologicalAbelianization.congr
    ((geometricFundamentalGroupKernelEquiv k κ X f y).trans E)

/-- A marked mixed arithmetic isomorphism determines an isomorphism of the
full geometric abelianizations, even at independently chosen geometric points.
The construction uses the actual first quotient and its actual arithmetic
kernel, with no boundary preservation or rank assumption. -/
def geometricAbelianizationEquivOfMarkedMixed
    (k κ : Type u) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    {X₁ X₂ : Scheme.{u}}
    [CompactSpace X₁] [QuasiSeparatedSpace X₁]
    [CompactSpace X₂] [QuasiSeparatedSpace X₂]
    (f₁ : X₁ ⟶ Spec (.of k)) (f₂ : X₂ ⟶ Spec (.of k))
    [GeometricallyConnected f₁] [GeometricallyConnected f₂]
    [ConnectedSpace (pullback (Spec.algebraMap k κ) f₁ : Scheme)]
    [ConnectedSpace (pullback (Spec.algebraMap k κ) f₂ : Scheme)]
    {Ω₁ Ω₂ Ωg₁ Ωg₂ : Type u}
    [Field Ω₁] [Field Ω₂] [Field Ωg₁] [Field Ωg₂]
    [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Ωg₁] [IsSepClosed Ωg₂]
    (x₁ : Spec (.of Ω₁) ⟶ X₁) (x₂ : Spec (.of Ω₂) ⟶ X₂)
    (y₁ : Spec (.of Ωg₁) ⟶ pullback (Spec.algebraMap k κ) f₁)
    (y₂ : Spec (.of Ωg₂) ⟶ pullback (Spec.algebraMap k κ) f₂)
    (sigma : Set ℕ)
    (e : ArithmeticQuotient sigma
        (arithmeticFundamentalGroupHom k κ f₁ x₁).toMonoidHom.ker ≃ₜ*
      ArithmeticQuotient sigma
        (arithmeticFundamentalGroupHom k κ f₂ x₂).toMonoidHom.ker)
    (he : ∀ z, arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ f₂ x₂) (e z) =
      arithmeticProjection sigma (arithmeticFundamentalGroupHom k κ f₁ x₁) z) :
    TopologicalAbelianization (π₁ᵉᵗ(y₁)) ≃ₜ* TopologicalAbelianization (π₁ᵉᵗ(y₂)) := by
  let π₁ := arithmeticFundamentalGroupHom k κ f₁ x₁
  let π₂ := arithmeticFundamentalGroupHom k κ f₂ x₂
  let F := firstEquivOfMarked sigma π₁ π₂ e he
  let E := ProCGroups.kernelContinuousMulEquiv F
    (arithmeticFirstProjection π₁).toMonoidHom
    (arithmeticFirstProjection π₂).toMonoidHom
    (firstEquivOfMarked_over_base sigma π₁ π₂ e he)
  exact (geometricAbelianizationEquivArithmeticKernel k κ f₁ x₁ y₁).trans
    ((arithmeticFirstGeometricEquiv π₁).trans
      (E.trans ((arithmeticFirstGeometricEquiv π₂).symm.trans
        (geometricAbelianizationEquivArithmeticKernel k κ f₂ x₂ y₂).symm)))

end AnabelianGeometry.ArithmeticIsomorphisms
