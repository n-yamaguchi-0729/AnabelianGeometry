/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticKernelEquivalence
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualEquivalence
public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianConjugation
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MetabelianQuotients.MetabelianOuterSchemeIsomorphism
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SolvableQuotientEquivalence

/-!
# Naturality of the actual arithmetic and geometric metabelian quotients

An arithmetic and geometric comparison on the original fundamental groups
induces the same comparison on their retained groups. In particular the
map on the geometric abelianization uses the original geometric
representatives and the same arithmetic equivalence.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] proCResidualCore_isClosed

local instance compactRetainedNaturalityKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (X Y : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (specMap k κ) f : Scheme)]
    [ConnectedSpace (Limits.pullback (specMap k κ) g : Scheme)]
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f)
    (y : Spec (.of Ω') ⟶ Limits.pullback (specMap k κ) g)
    (p : ℕ) [Fact p.Prime]

/-- On each original geometric representative, a commuting square of the
original groups remains the same square in the actual retained groups. -/
theorem markedMetabelianKernel_mk_natural :
    let q₁ := arithmeticFundamentalGroupHom k κ f (x ≫ Limits.pullback.snd (specMap k κ) f)
    let q₂ := arithmeticFundamentalGroupHom k κ g (y ≫ Limits.pullback.snd (specMap k κ) g)
    let i₁ := fundamentalGroupHom (Limits.pullback.snd (specMap k κ) f) x
    let i₂ := fundamentalGroupHom (Limits.pullback.snd (specMap k κ) g) y
    ∀ (e : OverQuotientEquiv q₁.toMonoidHom q₂.toMonoidHom)
      (d : Aut (fiber x) ≃ₜ* Aut (fiber y)),
      (∀ z, e.val (i₁ z) = i₂ (d z)) →
      let Φ := e.proPMetabelian p q₁ q₂
      let E₁ := geometricProPMetabelianKernelEquiv k κ X f x p
      let E₂ := geometricProPMetabelianKernelEquiv k κ Y g y p
      ∀ z : Aut (fiber x),
        Φ.val (E₁ (proPMetabelianMk p (Aut (fiber x)) z)) =
          (E₂ (proPMetabelianMk p (Aut (fiber y)) (d z)) :
            ArithmeticProPMetabelianQuotient p q₂) := by
  intro q₁ q₂ i₁ i₂ e d hd Φ E₁ E₂ z
  calc
    Φ.val (E₁ (proPMetabelianMk p (Aut (fiber x)) z)) =
        Φ.val (arithmeticProPMetabelianMk p q₁ (i₁ z)) :=
      congrArg Φ.val (geometricProPMetabelianKernelEquiv_apply_mk k κ X f x p z)
    _ = arithmeticProPMetabelianMk p q₂ (e.val (i₁ z)) :=
      arithmeticProPMetabelianCongr_apply_mk p q₁ q₂ e.val e.property (i₁ z)
    _ = arithmeticProPMetabelianMk p q₂ (i₂ (d z)) :=
      congrArg (arithmeticProPMetabelianMk p q₂) (hd z)
    _ = (E₂ (proPMetabelianMk p (Aut (fiber y)) (d z)) :
        ArithmeticProPMetabelianQuotient p q₂) :=
      (geometricProPMetabelianKernelEquiv_apply_mk k κ Y g y p (d z)).symm

end AnabelianGeometry.GeometricFundamentalGroup
