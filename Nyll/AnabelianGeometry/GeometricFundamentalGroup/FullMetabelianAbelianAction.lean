/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.ArithmeticMetabelianKernel
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianAbelianAction
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence

/-! # Original abelian actions on the full arithmetic metabelian kernel -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.GeometricFundamentalGroup

local instance compactFullMetabelianProjectionKernel
    {P Q : Type*} [Group P] [TopologicalSpace P] [CompactSpace P]
    [Group Q] [TopologicalSpace Q] [T2Space Q] (p : P →ₜ* Q) :
    CompactSpace p.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker p).isClosedEmbedding_subtypeVal.compactSpace

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
  [ConnectedSpace (Limits.pullback (specMap k K) f : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ Limits.pullback (specMap k K) f)

local notation "ι" => fundamentalGroupHom (Limits.pullback.snd (specMap k K) f) x
local notation "p" => arithmeticFundamentalGroupHom k K f
  (x ≫ Limits.pullback.snd (specMap k K) f)
local notation "D" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom p)

/-- The actual arithmetic metabelian kernel is the full geometric
metabelian quotient on the original étale representatives. -/
def geometricMetabelianArithmeticKernelEquiv :
    MaxSolvQuot π₁ᵉᵗ(x) 2 ≃ₜ* (arithmeticMetabelianProjection p).toMonoidHom.ker :=
  (topMaxSolvQuotCongr (geometricFundamentalGroupKernelEquiv k K X f x) 2).trans
    (arithmeticMetabelianGeometricEquiv p)

/-- The full geometric comparison uses the original projection at the
chosen geometric point, then the actual metabelian projection. -/
theorem geometricMetabelianArithmeticKernelEquiv_apply_mk (g : π₁ᵉᵗ(x)) :
    (geometricMetabelianArithmeticKernelEquiv k K X f x (toMaxSolvQuot _ 2 g) :
      ArithmeticMetabelianQuotient D) =
      arithmeticMetabelianMk D (ι g) := rfl

/-- Identify the abelianization of the full arithmetic metabelian kernel
with the original geometric abelianization. -/
def geometricMetabelianArithmeticKernelAbelianEquiv :
    TopologicalAbelianization π₁ᵉᵗ(x) ≃ₜ*
      TopologicalAbelianization (arithmeticMetabelianProjection p).toMonoidHom.ker :=
  (metabelianAbelianizationEquiv _).trans
    (TopologicalAbelianization.congr (geometricMetabelianArithmeticKernelEquiv k K X f x))

/-- Conjugation by a retained original representative induces
the original geometric Galois action at its original label. -/
theorem geometricMetabelianArithmeticKernelAbelianEquiv_equivariant_mk
    (a : π₁ᵉᵗ(x ≫ Limits.pullback.snd (specMap k K) f)) (g : π₁ᵉᵗ(x)) :
    let B := geometricMetabelianArithmeticKernelAbelianEquiv k K X f x
    let P := arithmeticMetabelianProjection p
    let γ := arithmeticMetabelianMk D a
    let z := TopologicalAbelianization.mk _ g
    B (geometricAbelianGaloisAction k K X f x (p a) z) =
      TopologicalAbelianization.congr
        (Subgroup.conjNormalContinuousMulEquiv P.toMonoidHom.ker γ) (B z) := by
  intro B P γ z
  let E := geometricMetabelianArithmeticKernelEquiv k K X f x
  let e := geometricFundamentalGroupKernelEquiv k K X f x
  let q := arithmeticMetabelianMk D
  let w := e.symm (MulAut.conjNormal a (e g))
  have hw : ι w = a * ι g * a⁻¹ :=
    congrArg Subtype.val (e.apply_symm_apply (MulAut.conjNormal a (e g)))
  have hAct := geometricAbelianGaloisAction_mk_of_conjugate k K X f x a g w hw
  have hA (h : π₁ᵉᵗ(x)) : B (TopologicalAbelianization.mk _ h) =
      TopologicalAbelianization.mk _ (E (toMaxSolvQuot _ 2 h)) := rfl
  let C := Subgroup.conjNormalContinuousMulEquiv P.toMonoidHom.ker γ
  have hC : E (toMaxSolvQuot _ 2 w) = C (E (toMaxSolvQuot _ 2 g)) := by
    apply Subtype.ext
    change (E (toMaxSolvQuot _ 2 w) : ArithmeticMetabelianQuotient D) =
      q a * (E (toMaxSolvQuot _ 2 g) : ArithmeticMetabelianQuotient D) * (q a)⁻¹
    rw [geometricMetabelianArithmeticKernelEquiv_apply_mk,
      geometricMetabelianArithmeticKernelEquiv_apply_mk, hw, map_mul, map_mul, map_inv]
  calc
    _ = B (TopologicalAbelianization.mk _ w) := congrArg B hAct
    _ = TopologicalAbelianization.mk _ (E (toMaxSolvQuot _ 2 w)) := hA w
    _ = TopologicalAbelianization.mk _ (C (E (toMaxSolvQuot _ 2 g))) :=
      congrArg (TopologicalAbelianization.mk _) hC
    _ = TopologicalAbelianization.congr C
        (TopologicalAbelianization.mk _ (E (toMaxSolvQuot _ 2 g))) :=
      (TopologicalAbelianization.congr_apply_mk C _).symm
    _ = TopologicalAbelianization.congr C (B z) :=
      congrArg (TopologicalAbelianization.congr C) (hA g).symm

/-- The original geometric Galois action is the abelianized action of
every arithmetic representative in the full metabelian quotient. -/
theorem geometricMetabelianArithmeticKernelAbelianEquiv_equivariant
    (γ : ArithmeticMetabelianQuotient D) (z : TopologicalAbelianization π₁ᵉᵗ(x)) :
    let B := geometricMetabelianArithmeticKernelAbelianEquiv k K X f x
    let P := arithmeticMetabelianProjection p
    B (geometricAbelianGaloisAction k K X f x (P γ) z) =
      TopologicalAbelianization.congr
        (Subgroup.conjNormalContinuousMulEquiv P.toMonoidHom.ker γ) (B z) := by
  intro B P
  let q : π₁ᵉᵗ(x ≫ Limits.pullback.snd (specMap k K) f) →ₜ*
      ArithmeticMetabelianQuotient D := arithmeticMetabelianMk D
  let F (d : ArithmeticMetabelianQuotient D) (w : TopologicalAbelianization π₁ᵉᵗ(x)) :=
    B (geometricAbelianGaloisAction k K X f x (P d) w)
  let G (d : ArithmeticMetabelianQuotient D) (w : TopologicalAbelianization π₁ᵉᵗ(x)) :=
    TopologicalAbelianization.congr
      (Subgroup.conjNormalContinuousMulEquiv P.toMonoidHom.ker d) (B w)
  have hMk (a : π₁ᵉᵗ(x ≫ Limits.pullback.snd (specMap k K) f)) (g : π₁ᵉᵗ(x)) :
      F (q a) (TopologicalAbelianization.mk _ g) = G (q a) (TopologicalAbelianization.mk _ g) :=
    geometricMetabelianArithmeticKernelAbelianEquiv_equivariant_mk k K X f x a g
  change F γ z = G γ z
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  obtain ⟨a, ha⟩ := hq γ
  obtain ⟨g, hg⟩ := TopologicalAbelianization.surjective_mk π₁ᵉᵗ(x) z
  exact ha ▸ hg ▸ hMk a g

end AnabelianGeometry.GeometricFundamentalGroup
