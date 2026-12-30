/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import StacksFrontier.AlgebraicGeometry.SheafDescent.Basic

/-! # Frames and Stacks sectionwise trivializations

A frame gives linear coordinates on every open contained in its domain
and its frame locus. The inverses of the coordinate parametrizations form
the sectionwise trivialization used by the Stacks descent lemmas.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- The restriction of the section freely generates wherever it is defined in V. -/
def IsFrameOn (s : Γ(M, U)) (V : X.Opens) : Prop :=
  ∀ ⦃W : X.Opens⦄ (i : W ≤ U), W ≤ V →
    Function.Bijective (fun a : Γ(X, W) => a • (M.presheaf.map (homOfLE i).op s : Γ(M, W)))

namespace IsFrameOn

variable {s : Γ(M, U)} {V W : X.Opens}

/-- Linear parametrization by the scalar multiplying the frame. -/
noncomputable def parametrization (h : IsFrameOn s V) (i : W ≤ U) (j : W ≤ V) :
    Γ(X, W) ≃ₗ[Γ(X, W)] Γ(M, W) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Γ(X, W) Γ(M, W) (M.presheaf.map (homOfLE i).op s))
    (h i j)

lemma bijective (h : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) :
    Function.Bijective fun g : Γ(X, W) => g • (M.presheaf.map (homOfLE hWU).op s : Γ(M, W)) :=
  (h.parametrization hWU hWV).bijective

lemma existsUnique (h : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) (x : Γ(M, W)) :
    ∃! g : Γ(X, W), g • M.presheaf.map (homOfLE hWU).op s = x := by
  let e := h.parametrization hWU hWV
  change ∃! g : Γ(X, W), e g = x
  exact ⟨e.symm x, e.apply_symm_apply x,
    fun _ hx => e.injective (hx.trans (e.apply_symm_apply x).symm)⟩

lemma smul_eq_zero_iff (h : IsFrameOn s V) {W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V) (g : Γ(X, W)) :
    g • M.presheaf.map (homOfLE hWU).op s = 0 ↔ g = 0 := by
  let e := h.parametrization hWU hWV
  change e g = 0 ↔ g = 0
  exact ⟨fun hg => e.injective (hg.trans (map_zero e).symm),
    fun hg => (congrArg e hg).trans (map_zero e)⟩

/-- The range of test opens depends only on the intersection with U. -/
lemma mono_inf (h : IsFrameOn s V) {V' : X.Opens} (k : V' ⊓ U ≤ V) : IsFrameOn s V' :=
  fun _ i j => h i ((le_inf j i).trans k)

lemma mono (h : IsFrameOn s V) {V' : X.Opens} (hV' : V' ≤ V) : IsFrameOn s V' :=
  h.mono_inf (inf_le_left.trans hV')

lemma of_inf (h : IsFrameOn s (V ⊓ U)) : IsFrameOn s V :=
  h.mono_inf le_rfl

lemma inf_iff : IsFrameOn s (V ⊓ U) ↔ IsFrameOn s V :=
  ⟨of_inf, fun h => h.mono inf_le_left⟩

private lemma restrict_twice {A B : X.Opens} (i : A ⟶ U) (j : B ⟶ A) :
    M.presheaf.map j.op (M.presheaf.map i.op s) =
      M.presheaf.map (homOfLE (j.le.trans i.le)).op s :=
  (PresheafOfModules.map_comp_apply M.val i.op j.op s).symm

lemma map (h : IsFrameOn s V) {U' : X.Opens} (i : U' ⟶ U) :
    IsFrameOn (M.presheaf.map i.op s) V := by
  intro A j k
  rw [restrict_twice]
  exact h (j.trans i.le) k

/-- The coordinate family of a frame, in the form used by Stacks. -/
noncomputable def toTrivialization (h : IsFrameOn s V) (i : W ≤ U) (j : W ≤ V) :
    Stacks.SheafDescent.Trivialization X.presheaf M.val W where
  θ A f := (h.parametrization (f.le.trans i) (f.le.trans j)).symm
  θ_naturality {A B} f g x := by
    let e := h.parametrization (f.le.trans i) (f.le.trans j)
    let d := h.parametrization ((g ≫ f).le.trans i) ((g ≫ f).le.trans j)
    change d.symm (M.presheaf.map g.op x) = X.presheaf.map g.op (e.symm x)
    apply d.injective
    rw [LinearEquiv.apply_symm_apply]
    refine (congrArg (M.presheaf.map g.op) (e.apply_symm_apply x).symm).trans ?_
    change M.presheaf.map g.op
      (e.symm x • M.presheaf.map (homOfLE (f.le.trans i)).op s) = _
    rw [M.map_smul, restrict_twice]; rfl

lemma map_iso {N : X.Modules} (h : IsFrameOn s V) (e : M ≅ N) :
    IsFrameOn (e.hom.app U s) V := by
  intro A i j
  have he : Function.Bijective (e.hom.app A) := by
    rw [← ConcreteCategory.isIso_iff_bijective]
    infer_instance
  have eq : (fun a : Γ(X, A) => a • N.presheaf.map (homOfLE i).op (e.hom.app U s)) =
      (e.hom.app A) ∘ (h.parametrization i j) := by
    funext a
    have nat : e.hom.app A (M.presheaf.map (homOfLE i).op s) =
        N.presheaf.map (homOfLE i).op (e.hom.app U s) :=
      PresheafOfModules.naturality_apply e.hom.val (homOfLE i).op s
    rw [← nat]
    exact (e.hom.app_smul a (M.presheaf.map (homOfLE i).op s)).symm
  rw [eq]
  exact he.comp (h.parametrization i j).bijective

end IsFrameOn
end AlgebraicGeometry.Scheme.Modules
