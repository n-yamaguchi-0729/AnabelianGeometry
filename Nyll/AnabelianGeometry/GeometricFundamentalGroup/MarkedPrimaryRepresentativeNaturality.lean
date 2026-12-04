module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.MarkedMetabelianKernelNaturality
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.MetabelianAbelianEquivalence

/-!
# The marked primary quotient on the original geometric representatives
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian ProCGroups.FiniteStepSolvableQuotients
open AnabelianGeometry.ArithmeticIsomorphisms

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] proCResidualCore_isClosed

local instance compactPrimaryNaturalityKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

/-- A compatible comparison of the original groups induces the same
primary geometric action on each original representative. -/
theorem markedPrimary_mk_natural
    (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (X Y : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (specMap k κ) f : Scheme)]
    [ConnectedSpace (Limits.pullback (specMap k κ) g : Scheme)]
    {Ω Ω' : Type} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (x : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f)
    (y : Spec (.of Ω') ⟶ Limits.pullback (specMap k κ) g)
    (p : ℕ) [Fact p.Prime] :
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
      let s₁ := (arithmeticProPMetabelianProjection p q₁).toMonoidHom
      let s₂ := (arithmeticProPMetabelianProjection p q₂).toMonoidHom
      let D := (E₁.trans (kernelContinuousMulEquiv Φ.val s₁ s₂ Φ.property)).trans E₂.symm
      ∀ z : Aut (fiber x),
        metabelianInducedAbelianEquiv D (metabelianAbelianProjection _
            (proPMetabelianMk p (Aut (fiber x)) z)) =
          metabelianAbelianProjection _ (proPMetabelianMk p (Aut (fiber y)) (d z)) := by
  intro q₁ q₂ i₁ i₂ e d hd Φ E₁ E₂ s₁ s₂ D z
  let a := proPMetabelianMk p (Aut (fiber x)) z
  let b := proPMetabelianMk p (Aut (fiber y)) (d z)
  have hD : D a = b := by
    apply E₂.injective
    apply Subtype.ext
    have ha : (E₂ (D a)).val = Φ.val (E₁ a) :=
      congrArg Subtype.val
        (E₂.apply_symm_apply (kernelContinuousMulEquiv Φ.val s₁ s₂ Φ.property (E₁ a)))
    exact ha.trans (markedMetabelianKernel_mk_natural k κ X Y f g x y p e d hd z)
  exact (metabelianInducedAbelianEquiv_projection D a).trans
    (congrArg (metabelianAbelianProjection _) hD)

end AnabelianGeometry.GeometricFundamentalGroup
