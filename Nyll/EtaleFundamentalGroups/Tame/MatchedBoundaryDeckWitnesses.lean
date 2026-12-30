/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Logic.Function.Basic

/-! # Corresponding pointed actions at matched finite labels -/

@[expose] public section

namespace EtaleFundamentalGroups.Tame

/-- Pointed actions of two representatives of matching labels intertwine when the action
comparison depends only on the labels. -/
theorem exists_intertwined_label_actions
    {D D' R R' L L' : Type*} (δ : D → D') (q : R → D) (q' : R' → D')
    (S : D → Type*) (S' : D' → Type*)
    (act : ∀ d, S d → L → L) (act' : ∀ d, S' d → L' → L')
    (P : R → (L → L) → Prop) (P' : R' → (L' → L') → Prop) (e : L → L')
    (h₁ : ∀ d, ∃ r, q r = d ∧ ∃ s : S d, P r (act d s))
    (h₂ : ∀ d, ∃ r, q' r = d ∧ ∃ s : S' d, P' r (act' d s))
    (he : ∀ r r', δ (q r) = q' r' → ∀ a a', P r a → P' r' a' →
      ∀ x, e (a x) = a' (e x)) :
    ∀ d, ∃ (s : S d) (s' : S' (δ d)), ∀ x, e (act d s x) = act' (δ d) s' (e x) := by
  intro d
  obtain ⟨r, hr, s, hs⟩ := h₁ d
  obtain ⟨r', hr', s', hs'⟩ := h₂ (δ d)
  exact ⟨s, s', he r r' ((congrArg δ hr).trans hr'.symm) (act d s) (act' (δ d) s') hs hs'⟩

end EtaleFundamentalGroups.Tame
