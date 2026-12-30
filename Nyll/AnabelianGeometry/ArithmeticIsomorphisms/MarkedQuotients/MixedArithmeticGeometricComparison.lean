/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricAction
public import Nyll.ProCGroups.Abelian.SigmaMixedMap
public import Nyll.ProCGroups.Abelian.SigmaArithmeticGeometricKernel

/-! # Geometric comparison from a marked mixed map -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.FiniteEtale CategoryTheory CategoryTheory.Limits
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) f : Scheme)]
  [ConnectedSpace (Limits.pullback (Spec.algebraMap k K) g : Scheme)]
  {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ Limits.pullback (Spec.algebraMap k K) f)
  (y : Spec (.of Λ) ⟶ Limits.pullback (Spec.algebraMap k K) g)
  (sigma : Set ℕ)

local notation "ιX" => fundamentalGroupHom (pullback.snd (Spec.algebraMap k K) f) x
local notation "ιY" => fundamentalGroupHom (pullback.snd (Spec.algebraMap k K) g) y
local notation "p" => arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd (Spec.algebraMap k K) f)
local notation "q" => arithmeticFundamentalGroupHom k K g (y ≫ pullback.snd (Spec.algebraMap k K) g)
local notation "GX" => π₁ᵉᵗ(x)
local notation "GY" => π₁ᵉᵗ(y)
local notation "DX" => MixedAbelianProSigma.Quotient (G := GX) sigma
local notation "DY" => MixedAbelianProSigma.Quotient (G := GY) sigma

/-- The geometric mixed group embeds as the actual kernel of the arithmetic
projection on the marked mixed quotient. -/
def geometricMixedArithmeticKernelEquiv :
    let P := p
    DX ≃ₜ* (arithmeticProjection sigma P).toMonoidHom.ker := by
  intro P
  exact (MixedAbelianProSigma.congr sigma (geometricFundamentalGroupKernelEquiv k K X f x)).trans
    (arithmeticGeometricKernelEquiv sigma P)

theorem geometricMixedArithmeticKernelEquiv_apply_mk (z : GX) :
    let P := p
    (geometricMixedArithmeticKernelEquiv k K f x sigma (MixedAbelianProSigma.mk sigma z) :
      ArithmeticQuotient sigma P.toMonoidHom.ker) =
        arithmeticMk sigma P.toMonoidHom.ker (ιX z) := by
  intro P
  change (arithmeticGeometricKernelEquiv sigma P
    ((MixedAbelianProSigma.congr sigma (geometricFundamentalGroupKernelEquiv k K X f x))
      (MixedAbelianProSigma.mk sigma z)) : ArithmeticQuotient sigma P.toMonoidHom.ker) = _
  rw [MixedAbelianProSigma.congr_apply_mk]
  exact arithmeticGeometricKernelEquiv_apply_mk sigma P
    (geometricFundamentalGroupKernelEquiv k K X f x z)

/-- The geometric isomorphism induced by the marked mixed arithmetic map
recovers the same full abelianization as its actual first quotient. -/
theorem exists_geometricMixedEquiv_with_abelianization :
    let P := p
    let Q := q
    ∀ (e : ArithmeticQuotient sigma P.toMonoidHom.ker ≃ₜ*
        ArithmeticQuotient sigma Q.toMonoidHom.ker)
      (he : ∀ z, arithmeticProjection sigma Q (e z) = arithmeticProjection sigma P z),
      ∃ E : DX ≃ₜ* DY,
        (∀ z : DX, (geometricMixedArithmeticKernelEquiv k K g y sigma (E z) :
          ArithmeticQuotient sigma Q.toMonoidHom.ker) =
          e (geometricMixedArithmeticKernelEquiv k K f x sigma z :
            ArithmeticQuotient sigma P.toMonoidHom.ker)) ∧
        ∀ a : TopologicalAbelianization GX,
          TopologicalAbelianization.congr E
              (TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma) a) =
            TopologicalAbelianization.map (MixedAbelianProSigma.mk sigma)
              (geometricAbelianEquivOfMixed k K f g x y sigma e he a) := by
  intro P Q e he
  let i := geometricMixedArithmeticKernelEquiv k K f x sigma
  let j := geometricMixedArithmeticKernelEquiv k K g y sigma
  let t := kernelContinuousMulEquiv e (arithmeticProjection sigma P).toMonoidHom
    (arithmeticProjection sigma Q).toMonoidHom he
  let E := (i.trans t).trans j.symm
  have hE (z : DX) : (j (E z) : ArithmeticQuotient sigma Q.toMonoidHom.ker) =
      e (i z : ArithmeticQuotient sigma P.toMonoidHom.ker) :=
    congrArg Subtype.val (j.apply_symm_apply (t (i z)))
  refine ⟨E, hE, ?_⟩
  intro a
  obtain ⟨v, rfl⟩ := TopologicalAbelianization.surjective_mk GX a
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective (kernel sigma GY)
    (E (MixedAbelianProSigma.mk sigma v))
  change MixedAbelianProSigma.mk sigma w = E (MixedAbelianProSigma.mk sigma v) at hw
  have hew := hE (MixedAbelianProSigma.mk sigma v)
  rw [← hw, geometricMixedArithmeticKernelEquiv_apply_mk,
    geometricMixedArithmeticKernelEquiv_apply_mk] at hew
  let EA := geometricAbelianEquivOfMixed k K f g x y sigma e he
  have hAw : EA (TopologicalAbelianization.mk GX v) = TopologicalAbelianization.mk GY w := by
    apply (geometricFirstKernelEquiv k K Y g y).injective
    apply Subtype.ext
    rw [geometricAbelianEquivOfMixed_first, geometricFirstKernelEquiv_apply_mk,
      geometricFirstKernelEquiv_apply_mk]
    have hh := congrArg (firstProjection Q.toMonoidHom.ker sigma) hew
    rw [← firstEquivOfMarked_firstProjection sigma P Q e he] at hh
    exact hh.symm
  rw [hAw]
  exact congrArg (TopologicalAbelianization.mk DY) hw.symm

end AnabelianGeometry.ArithmeticIsomorphisms
