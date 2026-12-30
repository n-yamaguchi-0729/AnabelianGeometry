/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.OpenImmersion
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.RestrictRefine

/-! # Two-open descent of module morphisms

Use the common refinement to check equality on every common image
open. The Stacks gluing theorem then applies to the two-element cover.
-/

@[expose] public section

open CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ModuleHomGlue

universe u

namespace AlgebraicGeometry.Scheme.Modules

private theorem image_of_eq {X Y : Scheme.{u}} {f g : Y ⟶ X}
    [IsOpenImmersion f] [IsOpenImmersion g] (e : f = g) (W : Y.Opens) :
    g ''ᵁ W = f ''ᵁ W := by
  subst g
  rfl

private theorem sameImage {X Y : Scheme.{u}} {f g : Y ⟶ X}
    [IsOpenImmersion f] [IsOpenImmersion g] (e : f = g) {M N : X.Modules}
    (a : M.restrict f ⟶ N.restrict f) (b : M.restrict g ⟶ N.restrict g)
    (hab : a = (restrictFunctorCongr e).hom.app M ≫ b ≫ (restrictFunctorCongr e).inv.app N)
    (W : Y.Opens) (V : X.Opens) (i : f ''ᵁ W = V) (j : g ''ᵁ W = V) :
    localApp f a i = localApp g b j := by
  subst g
  have eq : a = b := by
    rw [hab]
    apply hom_ext
    intro U
    ext m
    change N.presheaf.map (𝟙 (op (f ''ᵁ U)))
      (b.app U (M.presheaf.map (𝟙 (op (f ''ᵁ U))) m)) = b.app U m
    rw [M.presheaf.map_id, N.presheaf.map_id]
    rfl
  rw [eq]

theorem exists_hom_restrict_eq_of_isOpenImmersion
    {X Y₀ Y₁ Y₀₁ : Scheme.{u}} (f₀ : Y₀ ⟶ X) (f₁ : Y₁ ⟶ X) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (g₀ : Y₀₁ ⟶ Y₀) (g₁ : Y₀₁ ⟶ Y₁) [IsOpenImmersion g₀] [IsOpenImmersion g₁]
    (hg : g₀ ≫ f₀ = g₁ ≫ f₁) (hcov : f₀.opensRange ⊔ f₁.opensRange = ⊤)
    (hov : f₀.opensRange ⊓ f₁.opensRange ≤ (g₀ ≫ f₀).opensRange)
    {M N : X.Modules} (ψ₀ : M.restrict f₀ ⟶ N.restrict f₀) (ψ₁ : M.restrict f₁ ⟶ N.restrict f₁)
    (hψ : (restrictFunctorComp g₀ f₀).hom.app M ≫ (restrictFunctor
      g₀).map ψ₀ ≫
            (restrictFunctorComp g₀ f₀).inv.app N =
          (restrictFunctorCongr hg).hom.app M ≫
            (restrictFunctorComp g₁ f₁).hom.app M ≫
              (restrictFunctor g₁).map ψ₁ ≫
            (restrictFunctorComp g₁ f₁).inv.app N ≫
              (restrictFunctorCongr hg).inv.app N) :
    ∃ φ : M ⟶ N, (restrictFunctor f₀).map φ = ψ₀ ∧
      (restrictFunctor f₁).map φ = ψ₁ := by
  have compat : restrictComp f₀ g₀ ψ₀ = (restrictFunctorCongr hg).hom.app M ≫
      restrictComp f₁ g₁ ψ₁ ≫ (restrictFunctorCongr hg).inv.app N := by
    simpa only [restrictComp, Category.assoc] using hψ
  have agree {A : Y₀.Opens} {B : Y₁.Opens} {V : X.Opens}
      (i : f₀ ''ᵁ A = V) (j : f₁ ''ᵁ B = V) : localApp f₀ ψ₀ i = localApp f₁ ψ₁ j := by
    have inside : V ≤ (g₀ ≫ f₀).opensRange :=
      (le_inf (i.ge.trans (f₀.image_le_opensRange A))
        (j.ge.trans (f₁.image_le_opensRange B))).trans hov
    let W := (g₀ ≫ f₀) ⁻¹ᵁ V
    have first : (g₀ ≫ f₀) ''ᵁ W = V := by
      unfold W
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr inside]
    have second : (g₁ ≫ f₁) ''ᵁ W = V := (image_of_eq hg W).trans first
    exact localApp_eq_of_refinement f₀ f₁ g₀ g₁ ψ₀ ψ₁ (sameImage hg _ _ compat) i j first second
  let Z : ULift.{u} Bool → Scheme.{u} := fun b => cond b.down Y₀ Y₁
  let f : ∀ b, Z b ⟶ X
    | ⟨true⟩ => f₀
    | ⟨false⟩ => f₁
  have inst : ∀ b, IsOpenImmersion (f b) := by
    rintro ⟨b⟩
    cases b
    · exact inferInstanceAs (IsOpenImmersion f₁)
    · exact inferInstanceAs (IsOpenImmersion f₀)
  let ψ : ∀ b, M.restrict (f b) ⟶ N.restrict (f b)
    | ⟨true⟩ => ψ₀
    | ⟨false⟩ => ψ₁
  have cover : ⨆ b, f b ''ᵁ (⊤ : (Z b).Opens) = ⊤ := by
    apply top_unique
    refine hcov.ge.trans (sup_le ?_ ?_)
    · exact (Scheme.Hom.image_top_eq_opensRange f₀).ge.trans
        (le_iSup (fun b => f b ''ᵁ (⊤ : (Z b).Opens)) ⟨true⟩)
    · exact (Scheme.Hom.image_top_eq_opensRange f₁).ge.trans
        (le_iSup (fun b => f b ''ᵁ (⊤ : (Z b).Opens)) ⟨false⟩)
  have glued : ∃! φ : M ⟶ N, ∀ b, (restrictFunctor (f b)).map φ = ψ b := by
    apply existsUnique_hom_of_restrict_cover f cover ψ
    rintro ⟨b⟩ ⟨c⟩
    cases b <;> cases c <;> intro A B V i j
    · exact localApp_congr f₁ ψ₁ i j
    · exact (agree j i).symm
    · exact agree i j
    · exact localApp_congr f₀ ψ₀ i j
  obtain ⟨φ, hφ, _⟩ := glued
  exact ⟨φ, hφ ⟨true⟩, hφ ⟨false⟩⟩

end AlgebraicGeometry.Scheme.Modules
