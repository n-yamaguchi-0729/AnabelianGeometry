/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Sections.SectionsGluing
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
import Nyll.SchemeTheory.Modules.OpenImmersionUnit
import Nyll.SchemeTheory.Modules.Tensor.PullbackTensorObjIsoHomAppPullbackLocalSection
import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality
import Nyll.SchemeTheory.Modules.Tensor.TensorSectionRightUnitor

/-! # Tensoring sections with a frame

Over the whole scheme a frame gives an isomorphism from the unit. For
an arbitrary open use the Stacks comparison for the adjunction unit on
the image of an open immersion, applied to both sides of the tensor map.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

/-- Tensoring with a chosen basis of a rank-one module gives the actual
tensor-product linear equivalence on underlying elements. -/
theorem bijective_tmul_of_bijective_smul {R : Type*} [CommRing R]
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (t : N) (ht : Function.Bijective (fun r : R => r • t)) :
    Function.Bijective (fun m : M => m ⊗ₜ[R] t) := by
  let eN : R ≃ₗ[R] N := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R N t) ht
  let e : M ≃ₗ[R] M ⊗[R] N :=
    (TensorProduct.rid R M).symm.trans
      (TensorProduct.congr (LinearEquiv.refl R M) eN)
  have he : (fun m : M => m ⊗ₜ[R] t) = e := by
    funext m
    change m ⊗ₜ[R] t =
      TensorProduct.congr (LinearEquiv.refl R M) eN ((TensorProduct.rid R M).symm m)
    rw [TensorProduct.rid_symm_apply, TensorProduct.congr_tmul]
    change m ⊗ₜ[R] t = m ⊗ₜ[R] ((1 : R) • t)
    rw [one_smul]
  rw [he]
  exact e.bijective

variable {X : Scheme.{u}} (F : X.Modules) {L : X.Modules}
  {U V W : X.Opens} {s : Γ(L, U)}

private theorem tensorGlobalFrame {A : X.Opens} (hA : A = ⊤)
    {t : Γ(L, A)} (ht : IsFrameOn t A) :
    Function.Bijective (fun m : Γ(F, A) => tensorSections m t) := by
  subst A
  let φ : 𝟙_ X.Modules ⟶ L := unitHomEquivTop L t
  have iso : IsIso φ := by
    apply Hom.isIso_iff_isIso_app.mpr
    intro B
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ht (W := B) le_top le_top
  have one : φ.app ⊤ (unitSection ⊤) = t := by
    change (SheafOfModules.unitHomEquiv L φ).val (Opposite.op ⊤) = t
    exact (congrArg (fun a : L.sections => a.val (Opposite.op ⊤))
      (unitHomEquiv_unitHomEquivTop L t)).trans
        ((sectionsTopEquiv L).symm_apply_apply t)
  let e : F ≅ F ⊗ L := (ρ_ F).symm ≪≫ whiskerLeftIso F (asIso φ)
  have eq : (fun m : Γ(F, ⊤) => tensorSections m t) =
      (e.hom.app ⊤ : Γ(F, ⊤) → Γ(F ⊗ L, ⊤)) := by
    funext m
    have cancel : (ρ_ F).hom.app ⊤ (tensorSections m (unitSection ⊤)) = m :=
      (rightUnitor_hom_app_tensorSections m (1 : Γ(X, ⊤))).trans (one_smul _ _)
    have unit : (ρ_ F).inv.app ⊤ m = tensorSections m (unitSection ⊤) := by
      exact (congrArg ((ρ_ F).inv.app ⊤) cancel.symm).trans (by
        rw [← CategoryTheory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app,
          CategoryTheory.id_apply])
    change tensorSections m t = (F ◁ φ).app ⊤ ((ρ_ F).inv.app ⊤ m)
    rw [unit, whiskerLeft_app_tensorSections, one]
  rw [eq]
  exact ConcreteCategory.bijective_of_isIso _

/-- Tensoring with the given section is bijective on any subordinate open. -/
theorem IsFrameOn.bijective_tensorSections (hs : IsFrameOn s V)
    (hWU : W ≤ U) (hWV : W ≤ V) :
    Function.Bijective (fun m : Γ(F, W) =>
      Modules.tensorSections m (L.presheaf.map (homOfLE hWU).op s)) := by
  let t := L.presheaf.map (homOfLE hWU).op s
  have ht : IsFrameOn t W := (hs.map (homOfLE hWU)).mono hWV
  have onOpen (M : X.Modules) : Function.Bijective
      (fun m : Γ(M, W) => Modules.pullbackLocalSection W.ι m) :=
    bijective_unit_app_of_le_opensRange W.ι M W W.opensRange_ι.ge
  let e := pullbackTensorObjIso W.ι F L
  have hb := (ConcreteCategory.bijective_of_isIso (e.hom.app (W.ι ⁻¹ᵁ W))).comp (onOpen (F ⊗ L))
  apply (Function.Bijective.of_comp_iff' hb (fun m : Γ(F, W) => tensorSections m t)).mp
  have localPair := tensorGlobalFrame ((pullback W.ι).obj F) W.ι_preimage_self
    (ht.pullbackLocalSection W.ι)
  have eq : (fun m : Γ(F, W) =>
      e.hom.app (W.ι ⁻¹ᵁ W) (Modules.pullbackLocalSection W.ι (tensorSections m t))) =
      (fun m : Γ(F, W) => tensorSections (Modules.pullbackLocalSection W.ι m)
        (Modules.pullbackLocalSection W.ι t)) :=
    funext fun m => pullbackTensorObjIso_hom_app_pullbackLocalSection W.ι m t
  change Function.Bijective (fun m : Γ(F, W) =>
    e.hom.app (W.ι ⁻¹ᵁ W) (Modules.pullbackLocalSection W.ι (tensorSections m t)))
  rw [eq]
  exact localPair.comp (onOpen F)

theorem IsFrameOn.injective_tensorSections (hs : IsFrameOn s V)
    (hWU : W ≤ U) (hWV : W ≤ V) :
    Function.Injective (fun m : Γ(F, W) =>
      Modules.tensorSections m (L.presheaf.map (homOfLE hWU).op s)) := by
  exact (hs.bijective_tensorSections F hWU hWV).injective

/-- Every tensor section is locally a pure tensor with a specified frame
of its second factor. -/
theorem IsFrameOn.exists_local_tensor_preimage (hs : IsFrameOn s V)
    (hWU : W ≤ U) (hWV : W ≤ V) (y : Γ(F ⊗ L, W)) {x : X} (hx : x ∈ W) :
    ∃ W' : X.Opens, ∃ hW'W : W' ≤ W, x ∈ W' ∧
      ∃ m : Γ(F, W'),
        Modules.tensorSections m (L.presheaf.map (homOfLE (hW'W.trans hWU)).op s) =
          (F ⊗ L).presheaf.map (homOfLE hW'W).op y := by
  obtain ⟨m, hm⟩ := (hs.bijective_tensorSections F hWU hWV).surjective y
  refine ⟨W, le_rfl, hx, m, ?_⟩
  change tensorSections m (L.presheaf.map (homOfLE hWU).op s) = (F ⊗ L).presheaf.map (𝟙 _) y
  rw [(F ⊗ L).presheaf.map_id, CategoryTheory.id_apply]
  exact hm

end AlgebraicGeometry.Scheme.Modules
