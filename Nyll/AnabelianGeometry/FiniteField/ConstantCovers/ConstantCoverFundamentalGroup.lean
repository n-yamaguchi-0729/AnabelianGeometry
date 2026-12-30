/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.FiniteConstantFieldSection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverGroupTransport

/-!
# The actual constant-cover group as an arithmetic inverse image

The original pointed covering homomorphism identifies the fundamental group
of the actual finite constant cover with the arithmetic inverse image of its
fixing subgroup. Over a finite base, this identification preserves the literal
restriction labels for the cover's own arithmetic map over the fixed field.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u

/-- Equality of subgroups transports their inherited topological group structures. -/
def subgroupCongrContinuous
    {P : Type*} [Group P] [TopologicalSpace P] {H K : Subgroup P} (h : H = K) :
    H ≃ₜ* K where
  toMulEquiv := MulEquiv.subgroupCongr h
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ)
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ Spec (.of k))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)

/-- The original pointed inclusion identifies the actual constant-cover group
with the inverse image of the original constant-field fixing subgroup. -/
def constantCoverGroupEquivArithmeticPreimage :
    π₁ᵉᵗ(arithmeticConstantFieldLift k E κ f xi) ≃ₜ*
      arithmeticPreimage (arithmeticFundamentalGroupHom k κ f xi) G := by
  let W := (pullback f).obj (originalConstantFieldCover k E)
  let p := arithmeticConstantFieldLift k E κ f xi
  let hp := arithmeticConstantFieldLift_comp k E κ f xi
  have hstab : MulAction.stabilizer π₁ᵉᵗ(xi)
      ((fiberObjEquivHom xi W).symm (Over.homMk p hp)) =
      (arithmeticPreimage (arithmeticFundamentalGroupHom k κ f xi) G).toSubgroup :=
    (pointedFundamentalGroupHom_range_eq_stabilizer W p xi hp).symm.trans
      ((arithmeticConstantFieldLift_range_eq_comap_fixingSubgroup k κ E f xi).trans
        (congrArg (fun H : Subgroup Gal(κ/k) =>
          H.comap (arithmeticFundamentalGroupHom k κ f xi).toMonoidHom) hfix))
  exact (pointedCoverGroupEquivStabilizer W p xi hp).trans (subgroupCongrContinuous hstab)

/-- The equivalence evaluates to the original pointed-cover inclusion. -/
theorem constantCoverGroupEquivArithmeticPreimage_coe
    (γ : π₁ᵉᵗ(arithmeticConstantFieldLift k E κ f xi)) :
    (constantCoverGroupEquivArithmeticPreimage k κ E f xi G hfix γ : π₁ᵉᵗ(xi)) =
      pointedFundamentalGroupHom
        ((pullback f).obj (originalConstantFieldCover k E)).hom
        (arithmeticConstantFieldLift k E κ f xi) xi
        (arithmeticConstantFieldLift_comp k E κ f xi) γ :=
  pointedCoverGroupEquivStabilizer_coe
    ((pullback f).obj (originalConstantFieldCover k E))
    (arithmeticConstantFieldLift k E κ f xi) xi
    (arithmeticConstantFieldLift_comp k E κ f xi) γ

variable [Finite k] [IsSepClosure E κ]
  (e : G ≃ₜ* Gal(κ/E))
  (he : ∀ (σ : G) (x : κ), e σ x = (σ : Gal(κ/k)) x)

include he in
/-- Over a finite base field, the original covering equivalence respects the
specified literal `E`-arithmetic marking, without changing the equivalence. -/
theorem constantCoverGroupEquivArithmeticPreimage_arithmetic
    (γ : π₁ᵉᵗ(arithmeticConstantFieldLift k E κ f xi)) :
    reparametrizedArithmetic (arithmeticFundamentalGroupHom k κ f xi) G e
        (constantCoverGroupEquivArithmeticPreimage k κ E f xi G hfix γ) =
      arithmeticFundamentalGroupHom E κ
        (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
        (arithmeticConstantFieldLift k E κ f xi) γ := by
  apply AlgEquiv.restrictScalars_injective k
  let g : G := restrictedArithmetic (arithmeticFundamentalGroupHom k κ f xi) G
    (constantCoverGroupEquivArithmeticPreimage k κ E f xi G hfix γ)
  have heval : (e g).restrictScalars k = g.val := AlgEquiv.ext (he g)
  have hlabel : g.val = arithmeticFundamentalGroupHom k κ
      (((pullback f).obj (originalConstantFieldCover k E)).hom ≫ f)
      (arithmeticConstantFieldLift k E κ f xi) γ :=
    (congrArg (arithmeticFundamentalGroupHom k κ f xi)
      (constantCoverGroupEquivArithmeticPreimage_coe k κ E f xi G hfix γ)).trans
      (arithmeticFundamentalGroupHom_pointed_comp k κ
        ((pullback f).obj (originalConstantFieldCover k E)).hom f
        (arithmeticConstantFieldLift k E κ f xi) xi
        (arithmeticConstantFieldLift_comp k E κ f xi) γ)
  exact heval.trans (hlabel.trans
    (finiteConstantFieldLift_arithmetic_restriction k κ E f xi γ).symm)

end AnabelianGeometry.FiniteField.ArithmeticSection
