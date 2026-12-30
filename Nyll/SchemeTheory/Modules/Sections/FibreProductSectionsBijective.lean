/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-! # Evaluation of pullback squares on opens -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- Evaluate any cartesian square of modules in the category of sets. -/
theorem sectionsSquare {X : Scheme.{u}} {L A B C : X.Modules} {p : L ⟶ A} {q : L ⟶ B}
    {a : A ⟶ C} {b : B ⟶ C} (h : IsPullback p q a b) (U : X.Opens) :
    IsPullback (TypeCat.ofHom (fun x : Γ(L, U) => p.app U x))
      (TypeCat.ofHom (fun x : Γ(L, U) => q.app U x))
      (TypeCat.ofHom (fun x : Γ(A, U) => a.app U x))
      (TypeCat.ofHom (fun x : Γ(B, U) => b.app U x)) := by
  let eval := (sheafOfModulesEquivalence X).functor ⋙
    SheafOfModules.evaluation X.ringCatSheaf (op U) ⋙ CategoryTheory.forget _
  exact IsPullback.of_isLimit (isLimitPullbackConeMapOfIsLimit eval h.w h.isLimit)

theorem exists_fibreProduct_sections_bijective
    {X : Scheme.{u}} {N₀ N₁ N₀₁ : X.Modules} (a : N₀ ⟶ N₀₁) (b : N₁ ⟶ N₀₁) :
    ∃ (L : X.Modules) (π₀ : L ⟶ N₀) (π₁ : L ⟶ N₁), π₀ ≫ a = π₁ ≫ b ∧
      (∀ U : X.Opens, Function.Injective fun s : Γ(L, U) => (π₀.app U s, π₁.app U s)) ∧
      (∀ (U : X.Opens) (s₀ : Γ(N₀, U)) (s₁ : Γ(N₁, U)), a.app U s₀ = b.app U s₁ →
        ∃ s : Γ(L, U), π₀.app U s = s₀ ∧ π₁.app U s = s₁) := by
  refine ⟨Limits.pullback a b, pullback.fst a b, pullback.snd a b, pullback.condition, ?_, ?_⟩
  · intro U x y e
    exact Types.ext_of_isPullback (sectionsSquare (IsPullback.of_hasPullback a b) U)
      (congrArg Prod.fst e) (congrArg Prod.snd e)
  · intro U
    exact Types.exists_of_isPullback (sectionsSquare (IsPullback.of_hasPullback a b) U)

end AlgebraicGeometry.Scheme.Modules
