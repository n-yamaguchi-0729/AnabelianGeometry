/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantCoverFundamentalGroup

/-!
# The original geometric kernel on a finite constant cover

The literal arithmetic comparison identifies the cover's geometric kernel
with the restriction of the original geometric kernel to the arithmetic
inverse image. This supplies the kernel equality for the actual first and
mixed quotient comparisons.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u

variable (k κ : Type u) [Field k] [Finite k] [Field κ] [Algebra k κ]
  [IsSepClosure k κ] [IsSepClosed κ]
  (E : IntermediateField k κ) [IsSepClosure E κ]
  [IsFiniteEtale (Spec.map (CommRingCat.ofHom (algebraMap k E)))]
  {X : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ Spec (.of k))
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (xi : Spec (.of Ω) ⟶ X)
  (G : OpenSubgroup Gal(κ/k)) (hfix : E.fixingSubgroup = G.toSubgroup)
  (e : G ≃ₜ* Gal(κ/E))
  (he : ∀ (σ : G) (x : κ), e σ x = (σ : Gal(κ/k)) x)

include he in
/-- The actual constant-cover equivalence maps its geometric kernel onto the
restriction of the original geometric kernel, with no comparison assumption. -/
theorem constantCoverGroupEquivArithmeticPreimage_geometricKernel :
    (arithmeticFundamentalGroupHom E κ
      (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
      (arithmeticConstantFieldLift k E κ f xi)).ker.map
        (constantCoverGroupEquivArithmeticPreimage k κ E f xi G hfix).toMonoidHom =
      (arithmeticFundamentalGroupHom k κ f xi).ker.subgroupOf
        (arithmeticPreimage (arithmeticFundamentalGroupHom k κ f xi) G).toSubgroup := by
  let α := constantCoverGroupEquivArithmeticPreimage k κ E f xi G hfix
  let π := arithmeticFundamentalGroupHom k κ f xi
  let qE := arithmeticFundamentalGroupHom E κ
    (Limits.pullback.fst (originalConstantFieldCover k E).hom f)
    (arithmeticConstantFieldLift k E κ f xi)
  have hlabel (γ : π₁ᵉᵗ(arithmeticConstantFieldLift k E κ f xi)) :
      e (restrictedArithmetic π G (α γ)) = qE γ :=
    constantCoverGroupEquivArithmeticPreimage_arithmetic k κ E f xi G hfix e he γ
  ext x
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hzero : restrictedArithmetic π G (α γ) = 1 :=
      e.injective ((hlabel γ).trans (hγ.trans e.map_one.symm))
    exact congrArg (fun g : G => g.val) hzero
  · intro hx
    have hzero : restrictedArithmetic π G x = 1 := Subtype.ext hx
    refine ⟨α.symm x, ?_, α.apply_symm_apply x⟩
    calc
      qE (α.symm x) = e (restrictedArithmetic π G (α (α.symm x))) :=
        (hlabel (α.symm x)).symm
      _ = e (restrictedArithmetic π G x) :=
        congrArg (fun y => e (restrictedArithmetic π G y)) (α.apply_symm_apply x)
      _ = 1 := (congrArg e hzero).trans e.map_one

end AnabelianGeometry.FiniteField.ArithmeticSection
