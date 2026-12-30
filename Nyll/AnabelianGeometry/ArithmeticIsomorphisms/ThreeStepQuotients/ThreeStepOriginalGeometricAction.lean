/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedOuterGeometricAction
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.ThreeStepQuotients.ThreeStepMixedOuter
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ThreeStepFirstComparison

/-! # The action of a three-step outer class on the original geometric abelianization -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
  [ConnectedSpace (pullback (Spec.algebraMap k K) g : Scheme)]
  {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
  (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
  (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k K) g)
  (sigma : Set ℕ)

local notation "p" => arithmeticFundamentalGroupHom k K f
  (x ≫ pullback.snd (Spec.algebraMap k K) f)
local notation "q" => arithmeticFundamentalGroupHom k K g
  (y ≫ pullback.snd (Spec.algebraMap k K) g)

/-- The action of an arithmetic three-step outer class on the full geometric
topological abelianization of each original curve. -/
def geometricAbelianActionOfThreeStepOuter :
    OuterEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom →
    TopologicalAbelianization (Aut (fiber x)) ≃ₜ* TopologicalAbelianization (Aut (fiber y)) :=
  geometricAbelianActionOfMixedOuter k K f g x y sigma ∘ OuterEquiv.mixedOfThreeStep sigma p q

/-- On a representative, the outer action is the prescribed action of the
genuine comparison with the original mixed quotient. -/
theorem geometricAbelianActionOfThreeStepOuter_mk
    (e : OverQuotientEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom) :
    geometricAbelianActionOfThreeStepOuter k K f g x y sigma (OuterEquiv.mk e) =
      geometricAbelianEquivOfMixed k K f g x y sigma
        (mixedEquivOfThreeStep sigma p q e.val e.property)
        (mixedEquivOfThreeStep_over_base sigma p q e.val e.property) :=
  rfl

/-- An arithmetic comparison that sends the geometric representatives
according to a given group map induces its full geometric abelianization. -/
theorem geometricAbelianActionOfThreeStepOuter_mk_of_geometricSquare
    (e : OverQuotientEquiv (arithmeticThreeStepProjection p).toMonoidHom
      (arithmeticThreeStepProjection q).toMonoidHom)
    (d : Aut (fiber x) →ₜ* Aut (fiber y))
    (h : ∀ z : Aut (fiber x),
      e.val (arithmeticThreeStepMk (p).toMonoidHom.ker
        (fundamentalGroupHom (pullback.snd (Spec.algebraMap k K) f) x z)) =
        arithmeticThreeStepMk (q).toMonoidHom.ker
          (fundamentalGroupHom (pullback.snd (Spec.algebraMap k K) g) y (d z))) :
    ContinuousMonoidHom.ofClass
      (geometricAbelianActionOfThreeStepOuter k K f g x y sigma (OuterEquiv.mk e)) =
        TopologicalAbelianization.map d := by
  apply TopologicalAbelianization.hom_ext
  intro z
  change geometricAbelianActionOfThreeStepOuter k K f g x y sigma (OuterEquiv.mk e)
    (TopologicalAbelianization.mk _ z) = TopologicalAbelianization.mk _ (d z)
  rw [geometricAbelianActionOfThreeStepOuter_mk]
  apply (geometricFirstKernelEquiv k K Y g y).injective
  apply Subtype.ext
  rw [geometricAbelianEquivOfMixed_first, geometricFirstKernelEquiv_apply_mk,
    geometricFirstKernelEquiv_apply_mk]
  exact EtaleFundamentalGroups.firstEquivOfMarked_mixedOfThreeStep_apply_mk
    sigma p q e.val e.property _ _ (h z)

end AnabelianGeometry.ArithmeticIsomorphisms
