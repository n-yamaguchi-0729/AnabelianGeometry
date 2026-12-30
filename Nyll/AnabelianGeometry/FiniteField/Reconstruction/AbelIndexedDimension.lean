/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndexedCofinite
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelTupleDimension

/-! # Dimension comparison for finite sets of labels -/

@[expose] public section

namespace AlgebraicCurve.Constructible.CurveParameter

open Filter

universe u

variable {K X : Type u} [Field K] (c : CurveParameter K X) {S T : Type*}

/-- A relation on point arrays is constructible after arbitrary changes
of the parameter family. -/
def indexedRelation (r : (S → X) → (T → X) → Prop) : Prop :=
  ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
    (P : I → S → X) (Q : I → T → X),
    (∀ j, c.varies x (fun i => P i j)) → (∀ k, c.varies x (fun i => Q i k)) →
      Family x (fun i => r (P i) (Q i))

variable [Infinite X]

private theorem avoid_image_ordered {m n : ℕ} (e : S ≃ Fin m) (f : T ≃ Fin n)
    (hmn : m = n) {r : (S → X) → (T → X) → Prop}
    (hr : c.indexedRelation r) (hf : ∀ P, {Q | r P Q}.Finite)
    (hd : ∀ᶠ P in tupleCofinite m, ¬ ∃ Q, r (P ∘ e) Q) :
    ∀ᶠ Q in tupleCofinite n, ¬ ∃ P, r P (Q ∘ f) := by
  subst n
  let R (Q P : Fin m → X) := r (P ∘ e) (Q ∘ f)
  have hR : c.relation R := by
    intro I A _ _ x Q P hQ hP
    exact hr (fun i => P i ∘ e) (fun i => Q i ∘ f)
      (fun j => hP (e j)) (fun j => hQ (f j))
  have hQ := c.dichotomyTuple (p := fun Q => ∃ P, R Q P) (by
    intro I A _ _ x Q hQ
    refine c.projectTuple (p := fun i P => R (Q i) P) ?_
    intro J B _ _ y v P hv hP
    exact hR _ _ (c.substTuple hQ hv) hP)
  rcases hQ with hQ | hQ
  · have hf' (P : Fin m → X) : {Q | R Q P}.Finite :=
      (hf (P ∘ e)).preimage f.surjective.injective_comp_right.injOn
    obtain ⟨P, hP, Q, hQP⟩ := (hd.and (c.generic_image hR hQ hf')).exists
    exact (hP ⟨Q ∘ f, hQP⟩).elim
  · refine hQ.mono ?_
    rintro Q hn ⟨P, hP⟩
    obtain ⟨P, rfl⟩ := e.injective.surjective_comp_right P
    exact hn ⟨P, hP⟩

/-- A relation with finite fibers whose source and target have equally many
labels cannot send an exceptional set onto a general set. -/
theorem avoid_indexed_image [Fintype S] [Fintype T] (he : Fintype.card S = Fintype.card T)
    {r : (S → X) → (T → X) → Prop}
    (hr : c.indexedRelation r) (hf : ∀ P, {Q | r P Q}.Finite)
    (hd : ∀ᶠ P in indexedCofinite S, ¬ ∃ Q, r P Q) :
    ∀ᶠ Q in indexedCofinite T, ¬ ∃ P, r P Q := by
  rw [eventually_indexed_iff] at hd ⊢
  exact c.avoid_image_ordered (Fintype.equivFin S) (Fintype.equivFin T) he hr hf hd

end AlgebraicCurve.Constructible.CurveParameter
