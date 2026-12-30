/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelLinearConditions

/-! # Quantifiers over fixed finite-dimensional spaces -/

public section

namespace AlgebraicCurve.Constructible.Family

universe u

variable {K V : Type u} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]

private theorem exists_span (s : Finset V) :
    ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
      {p : I → V → Prop},
    (∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (f : J → V), Coordinates y x v → LinearFamily y f →
        Family y (fun j => p (v j) (f j))) →
    Family x (fun i => ∃ f ∈ Submodule.span K (s : Set V), p i f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro I A _ _ x p h
    refine (h id (fun _ => 0) (Coordinates.identity x) (LinearFamily.const 0)).congr ?_
    intro i
    rw [Finset.coe_empty, Submodule.span_empty]
    constructor
    · exact fun hp => ⟨0, Submodule.zero_mem _, hp⟩
    · rintro ⟨f, hf, hp⟩
      exact ((Submodule.mem_bot K).mp hf) ▸ hp
  | insert a s _ ih =>
    intro I A _ _ x p h
    let q (it : I × K) (f : V) := p it.1 (it.2 • a + f)
    have hq : Family (box x (line K))
        (fun it => ∃ f ∈ Submodule.span K (s : Set V), q it f) := by
      apply ih
      intro J B _ _ y v f hv hf
      have ht := ((Scalar.coordinate K).snd x).subst hv
      exact h (fun j => (v j).1) (fun j => (v j).2 • a + f j) ((Coordinates.fst _ _).comp hv)
        (((LinearFamily.const a).smul ht).add hf)
    refine (hq.exists_right (line_surjective K)).congr ?_
    intro i
    rw [Finset.coe_insert]
    constructor
    · rintro ⟨c, f, hf, hp⟩
      exact ⟨c • a + f, Submodule.mem_span_insert.mpr ⟨c, f, hf, rfl⟩, hp⟩
    · rintro ⟨f, hf, hp⟩
      obtain ⟨c, g, hg, rfl⟩ := Submodule.mem_span_insert.mp hf
      exact ⟨c, g, hg, hp⟩

variable {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}

theorem exists_vector [Module.Finite K V] {p : I → V → Prop}
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (f : J → V), Coordinates y x v → LinearFamily y f →
        Family y (fun j => p (v j) (f j))) :
    Family x (fun i => ∃ f, p i f) := by
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite K V).fg_top
  refine (exists_span s h).congr ?_
  intro i
  rw [hs]
  exact ⟨fun ⟨f, _, hp⟩ => ⟨f, hp⟩, fun ⟨f, hp⟩ => ⟨f, Submodule.mem_top, hp⟩⟩

theorem forall_vector [Module.Finite K V] {p : I → V → Prop}
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (f : J → V), Coordinates y x v → LinearFamily y f →
        Family y (fun j => p (v j) (f j))) :
    Family x (fun i => ∀ f, p i f) := by
  refine (exists_vector (p := fun i f => ¬p i f)
    (fun v f hv hf => (h v f hv hf).compl)).compl.congr ?_
  intro i
  simp only [not_exists, not_not]

end AlgebraicCurve.Constructible.Family
