/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.PencilConjugatePlaces
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Place orbits of a separable double cover

A single automorphism of the curve exchanges the two points in every
split fiber and fixes the point in every double fiber.
-/

@[expose] public section

namespace AlgebraicCurve.Place

open IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Two places have the same value on a rational function, allowing infinity. -/
def SamePencilFiber (x : F) (v w : Place K F) : Prop :=
  (∃ t : K, v.HasValue x t ∧ w.HasValue x t) ∨ (v.ord x < 0 ∧ w.ord x < 0)

variable [IsAlgClosed K] [IsCurveOver K F]

private theorem samePencilFiber_of_fix {x : F} (hx : x ≠ 0)
    (σ : F ≃ₐ[K] F) (hs : σ x = x) (v : Place K F) : SamePencilFiber x v (σ • v) := by
  have hr := v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed _)
  rcases v.ord_neg_or_hasValue_evalAt hr x hx with h | h
  · refine Or.inr ⟨h, ?_⟩
    have he := ord_smul σ v x
    rw [hs] at he
    exact he.trans_lt h
  · have he := (hasValue_smul_iff σ v x (v.evalAt x)).mpr h
    rw [hs] at he
    exact Or.inl ⟨_, h, he⟩

/-- The nontrivial relative automorphism is transitive on every geometric
fiber of a separable double cover. -/
theorem exists_deck_of_quadratic {x : F} (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F]
    (hd : Module.finrank K⟮x⟯ F = 2) :
    ∃ σ : F ≃ₐ[K] F, σ x = x ∧ ∀ v w : Place K F,
      SamePencilFiber x v w ↔ v = w ∨ σ • v = w := by
  have : Algebra.IsQuadraticExtension K⟮x⟯ F := { finrank_eq_two' := hd }
  have hcard : Nat.card (F ≃ₐ[K⟮x⟯] F) = 2 :=
    (IsGalois.card_aut_eq_finrank K⟮x⟯ F).trans hd
  obtain ⟨g, _, hu⟩ := (Nat.card_eq_two_iff' (1 : F ≃ₐ[K⟮x⟯] F)).mp hcard
  let σ := g.restrictScalars K
  have hs : σ x = x := g.commutes (⟨x, mem_adjoin_simple_self K x⟩ : K⟮x⟯)
  have hn : x ≠ 0 := fun he => hx (he.symm ▸ isAlgebraic_zero)
  refine ⟨σ, hs, fun v w => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := exists_conjugate_of_pencil_fiber hx h
    by_cases h1 : f = 1
    · subst f
      change (1 : F ≃ₐ[K] F) • v = w at hf
      rw [one_smul] at hf
      exact Or.inl hf
    · rw [hu f h1] at hf
      exact Or.inr hf
  · rintro (rfl | rfl)
    · have he := samePencilFiber_of_fix hn (1 : F ≃ₐ[K] F) rfl v
      rw [one_smul] at he
      exact he
    · exact samePencilFiber_of_fix hn σ hs v

end AlgebraicCurve.Place
