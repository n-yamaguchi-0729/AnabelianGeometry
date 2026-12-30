/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricAction

/-! # Geometric abelian representatives of the actual mixed comparison -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma

namespace AnabelianGeometry.ArithmeticIsomorphisms

universe u

/-- A pair of geometric representatives matched in the original mixed
quotient gives the corresponding equality on the full abelian action. -/
theorem geometricAbelianEquivOfMixed_apply_mk_of_matched_representatives
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [ConnectedSpace (pullback (Spec.algebraMap k K) f : Scheme)]
    [ConnectedSpace (pullback (Spec.algebraMap k K) g : Scheme)]
    {Ω Λ : Type u} [Field Ω] [IsSepClosed Ω] [Field Λ] [IsSepClosed Λ]
    (x : Spec (.of Ω) ⟶ pullback (Spec.algebraMap k K) f)
    (y : Spec (.of Λ) ⟶ pullback (Spec.algebraMap k K) g)
    (sigma : Set ℕ) :
    let px := pullback.snd (Spec.algebraMap k K) f
    let py := pullback.snd (Spec.algebraMap k K) g
    let π := arithmeticFundamentalGroupHom k K f (x ≫ px)
    let ρ := arithmeticFundamentalGroupHom k K g (y ≫ py)
    ∀ (e : ArithmeticQuotient sigma π.ker ≃ₜ* ArithmeticQuotient sigma ρ.ker)
      (he : ∀ w, arithmeticProjection sigma ρ (e w) = arithmeticProjection sigma π w)
      (a : π₁ᵉᵗ(x)) (b : π₁ᵉᵗ(y)),
    e (arithmeticMk sigma π.ker (fundamentalGroupHom px x a)) =
        arithmeticMk sigma ρ.ker (fundamentalGroupHom py y b) →
    geometricAbelianEquivOfMixed k K f g x y sigma e he (TopologicalAbelianization.mk _ a) =
      TopologicalAbelianization.mk _ b := by
  intro px py π ρ e he a b h
  apply (geometricFirstKernelEquiv k K Y g y).injective
  apply Subtype.ext
  rw [geometricAbelianEquivOfMixed_first, geometricFirstKernelEquiv_apply_mk,
    geometricFirstKernelEquiv_apply_mk]
  have hz := firstEquivOfMarked_firstProjection sigma π ρ e he
    (arithmeticMk sigma π.ker (fundamentalGroupHom px x a))
  change firstEquivOfMarked sigma π ρ e he
      (firstProjection π.ker sigma (arithmeticMk sigma π.ker (fundamentalGroupHom px x a))) =
    firstProjection ρ.ker sigma (e (arithmeticMk sigma π.ker (fundamentalGroupHom px x a))) at hz
  rw [h, firstProjection_apply_mk, firstProjection_apply_mk] at hz
  exact hz

end AnabelianGeometry.ArithmeticIsomorphisms
