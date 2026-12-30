module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.TameArithmeticProjection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.TwoPrimeSetArithmetic
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.CoverComparison.GeometricBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction

/-! # Marked tame arithmetic groups and actual geometric mixed quotients -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.Tame
open ProCGroups ProCGroups.ProC
open AnabelianGeometry.ArithmeticIsomorphisms

namespace EtaleFundamentalGroups.Tame

universe u

section Basepoint

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
  (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ C) [IsOpenImmersion j]
  {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ U) (y : Spec (.of Λ) ⟶ U)

/-- Over a geometrically connected curve, a tame fibre comparison can be
chosen to preserve the actual arithmetic marking. -/
theorem exists_tameArithmeticPreservingBasepointEquiv [GeometricallyConnected (j ≫ c)] :
    ∃ T : π₁ᵗ(c, j, x) ≃ₜ* π₁ᵗ(c, j, y),
      ∀ g, tameArithmeticProjection k κ c j y (T g) =
        tameArithmeticProjection k κ c j x g := by
  obtain ⟨t, ht⟩ := exists_arithmetic_preserving_fiberIso k κ (j ≫ c) x y
  refine ⟨tameBasepointChange c j t, ?_⟩
  intro g
  obtain ⟨h, rfl⟩ := tameProjection_surjective c j x g
  rw [tameBasepointChange_projection, tameArithmeticProjection_apply_projection,
    tameArithmeticProjection_apply_projection]
  exact ht h

end Basepoint

section Geometry

variable (k κ : Type u) [Field k] [CharZero k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] [IsSepClosure k κ]
    {C U : Scheme.{u}} [IsIntegral C] [IsIntegral U]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ C) [IsOpenImmersion j]
    [CompactSpace U] [QuasiSeparatedSpace U]
    [ConnectedSpace (pullback (Spec.algebraMap k κ) (j ≫ c) : Scheme)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k κ) (j ≫ c))

local notation "z" => y ≫ pullback.snd (Spec.algebraMap k κ) (j ≫ c)

/-- In characteristic zero, the actual geometric étale group identifies with
the geometric kernel of the original tame arithmetic group. -/
def tameArithmeticGeometricKernelEquivOfCharZero :
    π₁ᵉᵗ(y) ≃ₜ* (tameArithmeticProjection k κ c j z).toMonoidHom.ker :=
  (geometricFundamentalGroupKernelEquiv k κ U (j ≫ c) y).trans
    (kernelContinuousMulEquiv (tameProjectionEquivOfCharZero c j z)
      (arithmeticFundamentalGroupHom k κ (j ≫ c) z).toMonoidHom
      (tameArithmeticProjection k κ c j z).toMonoidHom
      (tameArithmeticProjection_apply_projection k κ c j z))

end Geometry

open ProCGroups.Abelian.MixedAbelianProSigma

section TwoCurves

variable (k κ : Type u) [Field k] [CharZero k] [Field κ] [Algebra k κ]
  [IsAlgClosure k κ] [IsSepClosure k κ]
  {C₁ C₂ U₁ U₂ : Scheme.{u}} [IsIntegral C₁] [IsIntegral C₂] [IsIntegral U₁] [IsIntegral U₂]
  (c₁ : C₁ ⟶ Spec (.of k)) (c₂ : C₂ ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c₁] [SmoothOfRelativeDimension 1 c₂]
  (j₁ : U₁ ⟶ C₁) (j₂ : U₂ ⟶ C₂) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
  [CompactSpace U₁] [CompactSpace U₂] [QuasiSeparatedSpace U₁] [QuasiSeparatedSpace U₂]
  [GeometricallyConnected (j₁ ≫ c₁)] [GeometricallyConnected (j₂ ≫ c₂)]
  [ConnectedSpace (pullback (Spec.algebraMap k κ) (j₁ ≫ c₁) : Scheme)]
  [ConnectedSpace (pullback (Spec.algebraMap k κ) (j₂ ≫ c₂) : Scheme)]
  {Ω₁ Ω₂ Λ₁ Λ₂ : Type u} [Field Ω₁] [Field Ω₂] [Field Λ₁] [Field Λ₂]
  [IsSepClosed Ω₁] [IsSepClosed Ω₂] [IsSepClosed Λ₁] [IsSepClosed Λ₂]
  (x₁ : Spec (.of Ω₁) ⟶ U₁) (x₂ : Spec (.of Ω₂) ⟶ U₂)
  (y₁ : Spec (.of Λ₁) ⟶ pullback (Spec.algebraMap k κ) (j₁ ≫ c₁))
  (y₂ : Spec (.of Λ₂) ⟶ pullback (Spec.algebraMap k κ) (j₂ ≫ c₂))

local notation "z₁" => y₁ ≫ pullback.snd (Spec.algebraMap k κ) (j₁ ≫ c₁)
local notation "z₂" => y₂ ≫ pullback.snd (Spec.algebraMap k κ) (j₂ ≫ c₂)

/-- An isomorphism of marked tame mixed quotients at the original points
gives an isomorphism of the actual geometric mixed quotients at the specified
geometric points. -/
theorem exists_geometricEtaleMixedEquiv_of_tameMarked_of_charZero
    (sigma sigma' : Set ℕ) :
    let π₁ := tameArithmeticProjection k κ c₁ j₁ x₁
    let π₂ := tameArithmeticProjection k κ c₂ j₂ x₂
    ∀ (e : TwoPrimeSet.ArithmeticQuotient sigma sigma' π₁.toMonoidHom.ker ≃ₜ*
        TwoPrimeSet.ArithmeticQuotient sigma sigma' π₂.toMonoidHom.ker)
      (_he : ∀ g, TwoPrimeSet.arithmeticProjection sigma sigma' π₂ (e g) =
        TwoPrimeSet.arithmeticProjection sigma sigma' π₁ g),
      Nonempty (TwoPrimeSet.Quotient (G := π₁ᵉᵗ(y₁)) sigma sigma' ≃ₜ*
        TwoPrimeSet.Quotient (G := π₁ᵉᵗ(y₂)) sigma sigma') := by
  intro π₁ π₂ e he
  let q₁ := tameArithmeticProjection k κ c₁ j₁ z₁
  let q₂ := tameArithmeticProjection k κ c₂ j₂ z₂
  obtain ⟨T₁, hT₁⟩ := exists_tameArithmeticPreservingBasepointEquiv k κ c₁ j₁ x₁ z₁
  obtain ⟨T₂, hT₂⟩ := exists_tameArithmeticPreservingBasepointEquiv k κ c₂ j₂ x₂ z₂
  let B₁ := TwoPrimeSet.arithmeticCongr sigma sigma' π₁ q₁ T₁ hT₁
  let B₂ := TwoPrimeSet.arithmeticCongr sigma sigma' π₂ q₂ T₂ hT₂
  let E := B₁.symm.trans (e.trans B₂)
  have hE (g : TwoPrimeSet.ArithmeticQuotient sigma sigma' q₁.toMonoidHom.ker) :
      TwoPrimeSet.arithmeticProjection sigma sigma' q₂ (E g) =
        TwoPrimeSet.arithmeticProjection sigma sigma' q₁ g := by
    change TwoPrimeSet.arithmeticProjection sigma sigma' q₂ (B₂ (e (B₁.symm g))) = _
    rw [TwoPrimeSet.arithmeticCongr_over_base, he,
      ← TwoPrimeSet.arithmeticCongr_over_base sigma sigma' π₁ q₁ T₁ hT₁,
      B₁.apply_symm_apply]
  let F := TwoPrimeSet.geometricEquivOfMarked sigma sigma' q₁ q₂ E hE
  have hClass := FiniteGroupClass.Hereditary.of_subgroupClosed_isomClosed
    (FiniteGroupClass.abelianSigmaByAbelianSigma_variety sigma sigma').subgroupClosed
    (FiniteGroupClass.isomClosed (FiniteGroupClass.abelianSigmaByAbelianSigma sigma sigma'))
  let A₁ := residualQuotientContinuousMulEquiv hClass
    (tameArithmeticGeometricKernelEquivOfCharZero k κ c₁ j₁ y₁)
  let A₂ := residualQuotientContinuousMulEquiv hClass
    (tameArithmeticGeometricKernelEquivOfCharZero k κ c₂ j₂ y₂)
  exact ⟨A₁.trans (F.trans A₂.symm)⟩

end TwoCurves

end EtaleFundamentalGroups.Tame
