/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Modules.Frames.Frames
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Nyll.SchemeTheory.Modules.LocalMorphisms
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections

/-! # Locality of frames

A section defines a morphism on the open where it lives. Applying the
Stacks local isomorphism criterion there detects the frame property and
also tests maps in local coordinates.
-/

@[expose] public section

universe u v

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

theorem IsFrameOn.of_iSup {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {ι : Type v} {s : Γ(M, U)} (V : ι → X.Opens) (h : ∀ i, IsFrameOn s (V i)) :
    IsFrameOn s (⨆ i, V i) := by
  intro W j k
  let t := M.presheaf.map (homOfLE j).op s
  let cover (i : ι) := W.ι ⁻¹ᵁ V i
  have full : ⨆ i, cover i = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show W.ι x ∈ ⨆ i, V i from k x.property)
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  apply FrameBridge.bijective_smul_of_isIso (τ := t)
  apply Hom.isIso_of_isIso_app_of_iSup_eq_top _ cover full
  intro i A hA
  have within : W.ι ''ᵁ A ≤ V i := (W.ι.image_mono hA).trans (W.ι.image_preimage_le (V i))
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ((h i).map (homOfLE j)) (FrameBridge.image_le W A) within

theorem bijective_smul_of_forall_exists_bijective_smul
    {X : Scheme.{u}} (M : X.Modules) (σ : Γ(M, ⊤)) (V : X.Opens)
    (h : ∀ x ∈ V, ∃ U : X.Opens, x ∈ U ∧ ∀ W : X.Opens, W ≤ U →
      Function.Bijective fun g : Γ(X, W) => g • (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op σ
          : Γ(M, W))) :
    Function.Bijective fun g : Γ(X, V) => g • (M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ :
        Γ(M, V)) :=
  by
    choose U hx hu using fun x : V => h x.val x.property
    have frames (x : V) : IsFrameOn σ (U x) := fun W _ j => hu x W j
    have cover : V ≤ ⨆ x : V, U x := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩
    exact IsFrameOn.of_iSup U frames le_top cover

theorem IsFrameOn.exists_isUnit_smul_eq {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {s s' : Γ(M, U)} {V : X.Opens} (hs : IsFrameOn s V) (hs' : IsFrameOn s' V)
    {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) :
    ∃ u : Γ(X, W), IsUnit u ∧
      u • M.presheaf.map (homOfLE hWU).op s = M.presheaf.map (homOfLE hWU).op s' := by
  let e := hs.parametrization hWU hWV
  let d := hs'.parametrization hWU hWV
  let f := d.trans e.symm
  refine ⟨f 1, ?_, ?_⟩
  · apply IsUnit.isUnit_iff_mulRight_bijective.mpr
    change Function.Bijective (fun a : Γ(X, W) => a * f 1)
    have eq : (fun a : Γ(X, W) => a * f 1) = (f : Γ(X, W) → Γ(X, W)) := by
      funext a
      change a • f 1 = f a
      exact (f.map_smul a 1).symm.trans (congrArg f (mul_one a))
    rw [eq]
    exact f.bijective
  · exact (e.apply_symm_apply (d 1)).trans (one_smul Γ(X, W) _)

theorem isIso_of_isFrameOn_of_iSup_eq_top {X : Scheme.{u}} {P Q : X.Modules}
    (μ : P ⟶ Q) {ι : Type v} (𝒱 : ι → X.Opens) (hcov : ⨆ i, 𝒱 i = ⊤)
    (p : ∀ i, Γ(P, 𝒱 i)) (q : ∀ i, Γ(Q, 𝒱 i))
    (hp : ∀ i, IsFrameOn (p i) (𝒱 i)) (hq : ∀ i, IsFrameOn (q i) (𝒱 i))
    (hμ : ∀ i, μ.app (𝒱 i) (p i) = q i) : IsIso μ := by
  apply Hom.isIso_of_isIso_app_of_iSup_eq_top μ 𝒱 hcov
  intro i W j
  let e := (hp i).parametrization j j
  let d := (hq i).parametrization j j
  have natural : μ.app W (P.presheaf.map (homOfLE j).op (p i)) =
      Q.presheaf.map (homOfLE j).op (q i) :=
    (PresheafOfModules.naturality_apply μ.val (homOfLE j).op (p i)).trans
      (congrArg (Q.presheaf.map (homOfLE j).op) (hμ i))
  have eq : μ.app W ∘ e = (d : Γ(X, W) → Γ(Q, W)) := by
    funext a
    exact (μ.app_smul a (P.presheaf.map (homOfLE j).op (p i))).trans
      (congrArg (fun y : Γ(Q, W) => a • y) natural)
  rw [ConcreteCategory.isIso_iff_bijective]
  apply (Function.Bijective.of_comp_iff (μ.app W) e.bijective).mp
  rw [eq]
  exact d.bijective

end AlgebraicGeometry.Scheme.Modules
