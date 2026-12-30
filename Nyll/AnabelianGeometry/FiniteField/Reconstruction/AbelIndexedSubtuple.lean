/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelIndexedDimension
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelPlaceParameter

/-! # Generic subtuples of independently chosen points -/

public section

namespace AlgebraicCurve.Constructible

open Filter

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  {n : ℕ}

/-- Permuting the order of general choices preserves a constructible
condition on tuples of places. -/
theorem eventually_tuple_permute (R : Place K F) (σ : Equiv.Perm (Fin n))
    {p : (Fin n → Place K F) → Prop}
    (h : ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
      (P : I → Fin n → Place K F), (∀ j, PointFamily x (fun i => P i j)) →
        Family x (fun i => p (P i)))
    (hp : ∀ᶠ P in tupleCofinite n, p P) :
    ∀ᶠ Q in tupleCofinite n, p (Q ∘ σ) := by
  have : Infinite (Place K F) := IsCurveOver.infinite_places R
  let r (P Q : Fin n → Place K F) := p P ∧ ∀ j, Q (σ j) = P j
  have hr : (placeParameter R).relation r := by
    intro I A _ _ x P Q hP hQ
    exact (h P hP).inter (Family.all fun j => PointFamily.equal R (hQ (σ j)) (hP j))
  have hd : ∀ᶠ P in tupleCofinite n, ∃ Q, r P Q := by
    filter_upwards [hp] with P hP
    exact ⟨P ∘ σ.symm, hP, fun j => congrArg P (σ.symm_apply_apply j)⟩
  have hf (Q : Fin n → Place K F) : {P | r P Q}.Finite := by
    refine (Set.finite_singleton (Q ∘ σ)).subset ?_
    rintro P ⟨-, hP⟩
    exact (funext hP).symm
  filter_upwards [(placeParameter R).generic_image hr hd hf] with Q hQ
  obtain ⟨P, hp', he⟩ := hQ
  rwa [show Q ∘ σ = P from funext he]

/-- A condition holding for general ordered n-tuples holds on any
prescribed n distinct labels in a larger finite family. -/
theorem eventually_indexed_subtuple {S : Type*} [Fintype S]
    (R : Place K F) (f : Fin n → S) (hf : Function.Injective f)
    {p : (Fin n → Place K F) → Prop}
    (h : ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
      (P : I → Fin n → Place K F), (∀ j, PointFamily x (fun i => P i j)) →
        Family x (fun i => p (P i)))
    (hp : ∀ᶠ P in tupleCofinite n, p P) :
    ∀ᶠ Q in indexedCofinite S, p (Q ∘ f) := by
  have hn : n ≤ Fintype.card S := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  let g := Fintype.equivFin S ∘ f
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hn) g
    (Fin.castLEEmb hn).injective ((Fintype.equivFin S).injective.comp hf)
  rw [eventually_indexed_iff]
  have he : σ ∘ Fin.castLE hn = g := funext hσ
  have h' := eventually_tuple_permute R σ
    (p := fun T => p (T ∘ Fin.castLE hn)) (fun T hT =>
      h (fun i => T i ∘ Fin.castLE hn) (fun j => hT (Fin.castLE hn j)))
    (eventually_tuple_prefix hn hp)
  filter_upwards [h'] with T hT
  change p (T ∘ (σ ∘ Fin.castLE hn)) at hT
  rw [he] at hT
  exact hT

end AlgebraicCurve.Constructible
