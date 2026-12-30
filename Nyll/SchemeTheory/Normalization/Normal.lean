/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-!
# Normal integral schemes

This file provides a focused normality interface for integral schemes.  The
definition is phrased on affine charts, and the basic stalk consequence is
recorded here so that normalization and divisor developments can share the
same notion without importing one another.
-/


@[expose] public section

noncomputable section

open TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- An integral scheme is normal when its nonempty affine charts are integrally closed. -/
class IsNormalIntegral (X : Scheme.{u}) [IsIntegral X] : Prop where
  /-- The section ring of every nonempty affine chart is integrally closed. -/
  isIntegrallyClosed (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed Γ(X, U)

namespace IsNormalIntegral

variable {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]

theorem affine_isIntegrallyClosed (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed Γ(X, U) :=
  IsNormalIntegral.isIntegrallyClosed U hU

/-- Normality on nonempty affine opens gives the Stacks stalkwise condition. -/
theorem isNormal (Y : Scheme.{u}) [IsIntegral Y] [IsNormalIntegral Y] : IsNormal Y :=
  (isNormal_iff_forall_affineOpen_normal Y).mpr fun U hU =>
    @affine_isIntegrallyClosed Y _ _ U.val U.property hU

/-- Every local ring of a normal integral scheme is integrally closed. -/
theorem stalk_isIntegrallyClosed (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) :=
  (isNormal X).stalk_normal x

/-- A nonempty open subscheme of a normal integral scheme is normal. -/
instance {U : X.Opens} [Nonempty U] : IsNormalIntegral U where
  isIntegrallyClosed V hV := by
    intro hVnonempty
    let : Nonempty V := hVnonempty
    let W : X.Opens := U.ι ''ᵁ V
    have hW : IsAffineOpen W := hV.image_of_isOpenImmersion U.ι
    let : Nonempty W := by
      obtain ⟨v⟩ := (inferInstance : Nonempty V)
      exact ⟨⟨U.ι.base v.val, ⟨v.val, v.property, rfl⟩⟩⟩
    let : IsIntegrallyClosed Γ(X, W) :=
      IsNormalIntegral.affine_isIntegrallyClosed W hW
    exact IsIntegrallyClosed.of_equiv
      (U.ι.appIso V).commRingCatIsoToRingEquiv

end IsNormalIntegral

/-- An integral scheme is normal if all of its local rings are integrally
closed.  This is the stalkwise constructor for `IsNormalIntegral`. -/
theorem IsNormalIntegral.of_stalks
    (X : Scheme.{u}) [IsIntegral X]
    (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsNormalIntegral X where
  isIntegrallyClosed U hU := by
    intro hUnonempty
    have hNormal : IsNormal X := ⟨fun x => inferInstance, h⟩
    exact (isNormal_iff_forall_affineOpen_normal X).mp hNormal ⟨U, hU⟩ hUnonempty

/-- An integral affine scheme whose global sections are integrally closed is normal. -/
theorem IsNormalIntegral.of_isAffine
    (X : Scheme.{u}) [IsIntegral X] [IsAffine X]
    [IsIntegrallyClosed Γ(X, ⊤)] :
    IsNormalIntegral X := by
  have hTop : IsNormalRing Γ(X, ⊤) := IsNormalRing.of_isIntegrallyClosed _
  have cover : ∃ (I : Type u) (U : I → X.affineOpens),
      IsOpenCover (fun i ↦ (U i : X.Opens)) ∧ ∀ i, IsNormalRing Γ(X, U i) :=
    ⟨PUnit, fun _ => ⟨⊤, isAffineOpen_top X⟩, IsOpenCover.mk iSup_const, fun _ => hTop⟩
  have hNormal : IsNormal X := ((isNormal_tfae X).out 1 3).mpr cover
  exact IsNormalIntegral.of_stalks X hNormal.stalk_normal

/-- The spectrum of an integrally closed domain is a normal integral
scheme. -/
instance isNormalIntegral_spec (R : CommRingCat.{u})
    [IsDomain R] [IsIntegrallyClosed R] :
    IsNormalIntegral (Spec R) := by
  let : IsIntegrallyClosed Γ(Spec R, ⊤) :=
    IsIntegrallyClosed.of_equiv
      (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  exact IsNormalIntegral.of_isAffine (Spec R)

end AlgebraicGeometry
