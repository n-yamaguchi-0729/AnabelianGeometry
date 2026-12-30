/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.OverQuotient.Basic
public import Nyll.AnabelianGeometry.ArithmeticIsomorphisms.MarkedQuotients.MixedGeometricAction

/-! # The original geometric action of a mixed outer class -/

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

local notation "πX" => arithmeticFundamentalGroupHom k K f
  (x ≫ pullback.snd (Spec.algebraMap k K) f)
local notation "πY" => arithmeticFundamentalGroupHom k K g
  (y ≫ pullback.snd (Spec.algebraMap k K) g)
local notation "AX" => geometricFirstKernelEquiv k K X f x
local notation "AY" => geometricFirstKernelEquiv k K Y g y
local notation "Marked" => OverQuotientEquiv
  (ContinuousMonoidHom.toMonoidHom (arithmeticProjection sigma πX))
  (ContinuousMonoidHom.toMonoidHom (arithmeticProjection sigma πY))

/-- Changing the mixed representative by a geometric inner automorphism
preserves its action on the full original geometric abelianization. -/
theorem geometricAbelianEquivOfMixed_eq_of_geometricInnerRelated
    {E F : Marked} (h : GeometricInnerRelated E F) :
    geometricAbelianEquivOfMixed k K f g x y sigma E.val E.property =
      geometricAbelianEquivOfMixed k K f g x y sigma F.val F.property := by
  obtain ⟨c, hc, hConj⟩ := h
  let p := πX
  let q := πY
  let p₁ := firstProjection p.ker sigma
  let q₁ := firstProjection q.ker sigma
  have hq : arithmeticFirstProjection q (q₁ c) = 1 :=
    (DFunLike.congr_fun (arithmeticFirstProjection_comp_firstProjection sigma q) c).trans hc
  let c₁ : (arithmeticFirstProjection q).ker := ⟨q₁ c, hq⟩
  let EA := geometricAbelianEquivOfMixed k K f g x y sigma E.val E.property
  let FA := geometricAbelianEquivOfMixed k K f g x y sigma F.val F.property
  apply ContinuousMulEquiv.ext
  intro z
  obtain ⟨a, ha⟩ := firstProjection_surjective p.ker sigma (AX z).val
  have hE := geometricAbelianEquivOfMixed_first k K f g x y sigma E.val E.property z
  have hF := geometricAbelianEquivOfMixed_first k K f g x y sigma F.val F.property z
  change (AY (EA z)).val = firstEquivOfMarked sigma p q E.val E.property (AX z).val at hE
  change (AY (FA z)).val = firstEquivOfMarked sigma p q F.val F.property (AX z).val at hF
  rw [← ha, firstEquivOfMarked_firstProjection] at hE hF
  have hResult : AY (FA z) = c₁ * AY (EA z) * c₁⁻¹ := by
    apply Subtype.ext
    change (AY (FA z)).val = q₁ c * (AY (EA z)).val * (q₁ c)⁻¹
    rw [hF, hConj a, map_mul, map_mul, map_inv, hE]
  have hAb : FA z = (AY).symm c₁ * EA z * ((AY).symm c₁)⁻¹ := by
    have hh := congrArg (AY).symm hResult
    simpa only [map_mul, map_inv, ContinuousMulEquiv.symm_apply_apply] using hh
  exact (hAb.trans (mul_inv_cancel_comm _ _)).symm

/-- The original geometric abelian action attached to a mixed outer class. -/
def geometricAbelianActionOfMixedOuter :
    OuterEquiv (arithmeticProjection sigma πX).toMonoidHom
      (arithmeticProjection sigma πY).toMonoidHom →
    (TopologicalAbelianization (Aut (fiber x)) ≃ₜ* TopologicalAbelianization (Aut (fiber y))) :=
  Quotient.lift
    (fun e : Marked => geometricAbelianEquivOfMixed k K f g x y sigma e.val e.property)
    (fun _ _ h => geometricAbelianEquivOfMixed_eq_of_geometricInnerRelated k K f g x y sigma h)

end AnabelianGeometry.ArithmeticIsomorphisms
