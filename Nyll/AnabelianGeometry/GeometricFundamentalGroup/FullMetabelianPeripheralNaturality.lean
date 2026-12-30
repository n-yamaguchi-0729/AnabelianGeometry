/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GeometricFundamentalGroup.FullMetabelianAbelianAction

/-! # Literal peripheral images under the full metabelian kernel comparison -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open ProCGroups ProCGroups.Abelian ProCGroups.Abelian.MixedAbelianProSigma
open ProCGroups.FiniteStepSolvableQuotients

namespace AnabelianGeometry.GeometricFundamentalGroup

variable (k K : Type) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
  (X : Scheme) [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k))
  [ConnectedSpace (pullback (specMap k K) f : Scheme)]
  {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ pullback (specMap k K) f)

local notation "ι" => fundamentalGroupHom (pullback.snd (specMap k K) f) x
local notation "p" => arithmeticFundamentalGroupHom k K f (x ≫ pullback.snd (specMap k K) f)
local notation "P" => arithmeticMetabelianProjection p
local notation "q" => arithmeticMetabelianMk (MonoidHom.ker (ContinuousMonoidHom.toMonoidHom p))
local notation "e" => geometricMetabelianArithmeticKernelEquiv k K X f x
local notation "π" => toMaxSolvQuot (π₁ᵉᵗ(x)) 2

/-- Equality between the original geometric and arithmetic inertia images transports to equality
of their literal images inside the full arithmetic metabelian kernel. -/
theorem fullMetabelianPeripheralImage_of_originalInertiaImage
    (I : Subgroup (π₁ᵉᵗ(x))) (J : Subgroup (π₁ᵉᵗ(x ≫ pullback.snd (specMap k K) f)))
    (h : I.map (ι).toMonoidHom = J) :
    (I.map π).map (e).toMulEquiv.toMonoidHom =
      (J.map (q).toMonoidHom).comap (P).toMonoidHom.ker.subtype := by
  let K₀ := (P).toMonoidHom.ker
  let e₀ := (e).toMulEquiv.toMonoidHom
  have hcomp : (K₀.subtype.comp e₀).comp π = (q).toMonoidHom.comp (ι).toMonoidHom :=
    MonoidHom.ext (geometricMetabelianArithmeticKernelEquiv_apply_mk k K X f x)
  have hmap : ((I.map π).map e₀).map K₀.subtype = J.map (q).toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map, hcomp, ← Subgroup.map_map, h]
  rw [← hmap, Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]

/-- This comparison also retains the base-point equality used to specify the original
arithmetic inertia image at a field chart. -/
theorem fullMetabelianPeripheralImage_of_pointedOriginalInertiaImage
    (s : Spec (.of Ω) ⟶ X) (hs : x ≫ pullback.snd (specMap k K) f = s)
    (I : Subgroup (π₁ᵉᵗ(x))) (J : Subgroup (π₁ᵉᵗ(s)))
    (h : I.map (pointedFundamentalGroupHom (pullback.snd (specMap k K) f) x s hs).toMonoidHom =
      J) :
    let p' := arithmeticFundamentalGroupHom k K f s
    let q' := arithmeticMetabelianMk p'.toMonoidHom.ker
    let P' := arithmeticMetabelianProjection p'
    let J' := (J.map q'.toMonoidHom).comap P'.toMonoidHom.ker.subtype
    (I.map π).map (e).toMulEquiv.toMonoidHom =
      (hs.symm ▸ J' : Subgroup (P).toMonoidHom.ker) := by
  subst s
  have heq : (pointedFundamentalGroupHom (pullback.snd (specMap k K) f)
      x (x ≫ pullback.snd (specMap k K) f) rfl).toMonoidHom = (ι).toMonoidHom := by
    exact MonoidHom.ext (pointedFundamentalGroupHom_apply _ _ _ rfl)
  rw [heq] at h
  exact fullMetabelianPeripheralImage_of_originalInertiaImage k K X f x I J h

end AnabelianGeometry.GeometricFundamentalGroup
