/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.FrameBridge
public import Mathlib.Util.WithWeakNamespace
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.SheafificationMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Frames.Frames

/-! # A frame represents the unit on a smaller open -/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

namespace FrameBridge

lemma image_le (W : X.Opens) (V : W.toScheme.Opens) : W.ι ''ᵁ V ≤ W := by
  exact le_trans (W.ι.image_le_opensRange V) W.opensRange_ι.le

/-- Functions on the subscheme have the same underlying values on the image. -/
abbrev secX (W : X.Opens) (V : W.toScheme.Opens) (a : Γ(W, V)) : Γ(X, W.ι ''ᵁ V) := a

/-- Restrict a section to the image of every open of the subscheme.
The unit represents such compatible families. -/
noncomputable def smulSectionHom (M : X.Modules) (W : X.Opens) (t : Γ(M, W)) :
    SheafOfModules.unit W.toScheme.ringCatSheaf ⟶ (restrictFunctor' W).obj M :=
  (SheafOfModules.unitHomEquiv _).symm
    (PresheafOfModules.sectionsMk (M := ((restrictFunctor' W).obj M).val)
      (fun V => LocalTrivialization.rM M (image_le W V.unop) t)
      (fun V _ i =>
        LocalTrivialization.rM_rM M (image_le W V.unop)
          (W.ι.opensFunctor.map i.unop).le t))

/-- A frame makes every component of its representing morphism invertible. -/
theorem isIso_smulSectionHom {M : X.Modules} {W : X.Opens} {t : Γ(M, W)}
    (h : IsFrameOn t W) : IsIso (smulSectionHom M W t) := by
  apply Hom.isIso_iff_isIso_app.mpr
  intro V
  rw [ConcreteCategory.isIso_iff_bijective]
  exact h (image_le W V) (image_le W V)

/-- The component on the entire subscheme detects bijectivity on the original open. -/
theorem bijective_smul_of_isIso {N : X.Modules} {W : X.Opens} {τ : Γ(N, W)}
    (h : IsIso (smulSectionHom N W τ)) :
    Function.Bijective fun g : Γ(X, W) => g • τ := by
  have transport (A : X.Opens) (e : A = W)
      (ha : Function.Bijective fun a : Γ(X, A) => a • LocalTrivialization.rM N e.le τ) :
      Function.Bijective fun a : Γ(X, W) => a • τ := by
    subst A
    rw [LocalTrivialization.rM_self] at ha
    exact ha
  apply transport _ W.ι_image_top
  exact (ConcreteCategory.isIso_iff_bijective _).mp (Hom.isIso_iff_isIso_app.mp h ⊤)

end FrameBridge

theorem IsFrameOn.nonempty_pullback_iso_unit {X : Scheme.{u}} {M : X.Modules}
    {U V : X.Opens} {s : Γ(M, U)} (h : IsFrameOn s V) (W : X.Opens)
    (hWU : W ≤ U) (hWV : W ≤ V) :
    Nonempty ((pullback W.ι).obj M ≅ SheafOfModules.unit W.toScheme.ringCatSheaf) := by
  let t := LocalTrivialization.rM M hWU s
  have ht : IsFrameOn t W := (h.map (homOfLE hWU)).mono hWV
  have iso := FrameBridge.isIso_smulSectionHom ht
  exact ⟨(FrameBridge.restrictFunctor'IsoPullback W).symm.app M ≪≫
    (asIso (FrameBridge.smulSectionHom M W t)).symm⟩

end AlgebraicGeometry.Scheme.Modules
