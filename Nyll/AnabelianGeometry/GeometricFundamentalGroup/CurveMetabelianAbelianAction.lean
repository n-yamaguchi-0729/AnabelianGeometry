/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.CurveMetabelianConjugation

/-! # Original abelian action of actual arithmetic metabelian conjugation

The action comparison uses representatives in the original arithmetic group
and the original geometric exact sequence. Consequently its Galois label is
the retained actual label, without an additional action compatibility premise.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.ProC ProCGroups.Abelian
open ProCGroups.Abelian.MixedAbelianProSigma ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.GeometricFundamentalGroup

attribute [local instance] proCResidualCore_isClosed residualQuotient_totallyDisconnectedSpace

local instance compactAbelianActionCurveKernel
    {A B : Type*} [Group A] [TopologicalSpace A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (q : A →ₜ* B) :
    CompactSpace q.toMonoidHom.ker :=
  (ContinuousMonoidHom.isClosed_ker q).isClosedEmbedding_subtypeVal.compactSpace

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ] [IsSepClosure k κ]
    (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Spec (.of k))
    [ConnectedSpace (Limits.pullback (specMap k κ) f : Scheme)]
    {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (xi : Spec (.of Ω) ⟶ Limits.pullback (specMap k κ) f)
    (p : ℕ) [Fact p.Prime]

/-- The actual geometric abelianization comparison on every original representative. -/
theorem geometricProPMetabelianConjugation_abelian_apply_mk
    (γ : ArithmeticProPMetabelianQuotient p
      (arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f)))
    (g : Aut (fiber xi)) :
    let π := ContinuousMonoidHom.quotientMk
      (proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi)))
    let σ := arithmeticProPMetabelianProjection p
      (arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f)) γ
    metabelianAbelianProjection _
        (geometricProPMetabelianConjugation k κ X f xi p γ
          (proPMetabelianMk p (Aut (fiber xi)) g)) =
      TopologicalAbelianization.map π
        (geometricAbelianGaloisAction k κ X f xi σ
          (TopologicalAbelianization.mk _ g)) := by
  intro π σ
  let q := arithmeticFundamentalGroupHom k κ f
    (xi ≫ Limits.pullback.snd (specMap k κ) f)
  let qout := (arithmeticMetabelianMk (arithmeticProPProjection p q).toMonoidHom.ker).comp
    (arithmeticProPMk p q.toMonoidHom.ker)
  have hsurj : Function.Surjective qout :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  obtain ⟨a, ha⟩ := hsurj γ
  let e₀ := geometricFundamentalGroupKernelEquiv k κ X f xi
  let w := e₀.symm (MulAut.conjNormal a (e₀ g))
  let ι := fundamentalGroupHom (Limits.pullback.snd (specMap k κ) f) xi
  have hw : ι w = a * ι g * a⁻¹ := by
    have h := congrArg Subtype.val (e₀.apply_symm_apply (MulAut.conjNormal a (e₀ g)))
    exact h
  have hσ : σ = q a := by
    change arithmeticProPMetabelianProjection p q γ = q a
    rw [← ha]
    rfl
  have haction : geometricAbelianGaloisAction k κ X f xi σ
      (TopologicalAbelianization.mk _ g) = TopologicalAbelianization.mk _ w := by
    rw [hσ]
    exact geometricAbelianGaloisAction_mk_of_conjugate k κ X f xi a g w hw
  have hconj : geometricProPMetabelianConjugation k κ X f xi p γ
      (proPMetabelianMk p (Aut (fiber xi)) g) =
        proPMetabelianMk p (Aut (fiber xi)) w := by
    let e := geometricProPMetabelianKernelEquiv k κ X f xi p
    apply e.injective
    apply Subtype.ext
    calc
      (e (geometricProPMetabelianConjugation k κ X f xi p γ
          (proPMetabelianMk p (Aut (fiber xi)) g)) : ArithmeticProPMetabelianQuotient p q) =
          γ * e (proPMetabelianMk p (Aut (fiber xi)) g) * γ⁻¹ :=
        geometricProPMetabelianConjugation_apply k κ X f xi p γ _
      _ = γ * qout (ι g) * γ⁻¹ := congrArg (fun z => γ * z * γ⁻¹)
        (geometricProPMetabelianKernelEquiv_apply_mk k κ X f xi p g)
      _ = qout (ι w) := by
        rw [hw, map_mul, map_mul, map_inv, ha]
      _ = e (proPMetabelianMk p (Aut (fiber xi)) w) :=
        (geometricProPMetabelianKernelEquiv_apply_mk k κ X f xi p w).symm
  rw [hconj, haction]
  rfl

/-- Any proved scalar formula for the original geometric Galois action
therefore holds on the original abelian projection of actual metabelian conjugation. -/
theorem geometricProPMetabelianConjugation_abelian_of_scalar
    (γ : ArithmeticProPMetabelianQuotient p
      (arithmeticFundamentalGroupHom k κ f
        (xi ≫ Limits.pullback.snd (specMap k κ) f)))
    {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    (φ : TopologicalAbelianization (Aut (fiber xi) ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) →ₜ* A)
    (s : A → A)
    (hscalar : ∀ x : TopologicalAbelianization (Aut (fiber xi)),
      φ (TopologicalAbelianization.map (ContinuousMonoidHom.quotientMk
        (proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))))
        (geometricAbelianGaloisAction k κ X f xi
          (arithmeticProPMetabelianProjection p
            (arithmeticFundamentalGroupHom k κ f
              (xi ≫ Limits.pullback.snd (specMap k κ) f)) γ) x)) =
        s (φ (TopologicalAbelianization.map (ContinuousMonoidHom.quotientMk
          (proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi)))) x)))
    (z : MaxSolvQuot (Aut (fiber xi) ⧸
      proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) 2) :
    φ (metabelianAbelianProjection _
      (geometricProPMetabelianConjugation k κ X f xi p γ z)) =
        s (φ (metabelianAbelianProjection _ z)) := by
  obtain ⟨z₀, rfl⟩ := continuousToMaxSolvQuot_surjective _ 2 z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective
    (proCResidualCore (FiniteGroupClass.pGroup p) (Aut (fiber xi))) z₀
  change φ (metabelianAbelianProjection _
    (geometricProPMetabelianConjugation k κ X f xi p γ
      (proPMetabelianMk p (Aut (fiber xi)) g))) = _
  rw [geometricProPMetabelianConjugation_abelian_apply_mk]
  exact hscalar (TopologicalAbelianization.mk _ g)

end AnabelianGeometry.GeometricFundamentalGroup
