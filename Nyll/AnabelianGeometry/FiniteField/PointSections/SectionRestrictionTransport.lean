/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.ConstantCovers.ConstantFieldSection
public import Nyll.AnabelianGeometry.FiniteField.PointSections.SectionTransport

/-!
# Marked section transport and finite constant restriction

Restricting a marked isomorphism to the original arithmetic preimages commutes
with reparametrization by the same constant-field isomorphism. In particular,
the full sections on the two actual constant covers still represent the
original transported section, with exactly the same arithmetic labels.
-/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.FiniteField.ArithmeticSection

universe u v w z

variable {P : Type u} {Q : Type v} {Γ : Type w} {Γ' : Type z}
  [Group P] [Group Q] [Group Γ] [Group Γ']
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace Γ] [TopologicalSpace Γ']
  {π : P →ₜ* Γ} {π' : Q →ₜ* Γ}
  (e : P ≃ₜ* Q) (he : ∀ x, π' (e x) = π x) (G : OpenSubgroup Γ)

/-- The restriction of the original marked isomorphism to the actual
arithmetic inverse images of the same open subgroup. -/
def arithmeticPreimageEquiv : arithmeticPreimage π G ≃ₜ* arithmeticPreimage π' G := by
  have hf (x : arithmeticPreimage π G) : e x.val ∈ arithmeticPreimage π' G := by
    change π' (e x.val) ∈ G
    rw [he]
    exact x.property
  have hg (y : arithmeticPreimage π' G) : e.symm y.val ∈ arithmeticPreimage π G := by
    change π (e.symm y.val) ∈ G
    rw [← he, e.apply_symm_apply]
    exact y.property
  exact
    { toFun x := ⟨e x.val, hf x⟩
      invFun y := ⟨e.symm y.val, hg y⟩
      left_inv x := Subtype.ext (e.symm_apply_apply x.val)
      right_inv y := Subtype.ext (e.apply_symm_apply y.val)
      map_mul' x y := Subtype.ext (e.map_mul x.val y.val)
      continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk hf
      continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk hg }

/-- Restriction retains the original marked map on every representative. -/
theorem arithmeticPreimageEquiv_coe (x : arithmeticPreimage π G) :
    (arithmeticPreimageEquiv e he G x : Q) = e x.val := rfl

/-- The restricted isomorphism retains the actual arithmetic labels. -/
theorem arithmeticPreimageEquiv_over_base (x : arithmeticPreimage π G) :
    restrictedArithmetic π' G (arithmeticPreimageEquiv e he G x) =
      restrictedArithmetic π G x := Subtype.ext (he x.val)

/-- The same chosen identification of the constant subgroup gives a marked
isomorphism over the new constant field. -/
theorem arithmeticPreimageEquiv_reparametrizedArithmetic (a : G ≃ₜ* Γ')
    (x : arithmeticPreimage π G) :
    reparametrizedArithmetic π' G a (arithmeticPreimageEquiv e he G x) =
      reparametrizedArithmetic π G a x :=
  congrArg a (arithmeticPreimageEquiv_over_base e he G x)

/-- Transporting the original section and then restricting constants gives
the same full section as restriction followed by the induced marked map. -/
theorem transport_reparametrizedSection (s : ArithmeticSection π G) (a : G ≃ₜ* Γ') :
    (s.reparametrizedSection a).transport (arithmeticPreimageEquiv e he G)
        (arithmeticPreimageEquiv_reparametrizedArithmetic e he G a) =
      (s.transport e he).reparametrizedSection a := by
  apply ArithmeticSection.ext
  apply ContinuousMonoidHom.ext
  intro g
  apply Subtype.ext
  rfl

end AnabelianGeometry.FiniteField.ArithmeticSection
