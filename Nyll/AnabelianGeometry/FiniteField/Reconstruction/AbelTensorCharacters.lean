/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.TensorProduct.Maps
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelConstructibleFamily

/-! # Products and quantification over a family of affine characters -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open scoped TensorProduct
open Algebra.TensorProduct

variable {K A B I J : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B]

/-- Character of a product, evaluated at the two given points. -/
noncomputable def pair (x : A →ₐ[K] K) (y : B →ₐ[K] K) : A ⊗[K] B →ₐ[K] K :=
  lift x y (fun _ _ => Commute.all _ _)

theorem pair_tmul (x : A →ₐ[K] K) (y : B →ₐ[K] K) (a : A) (b : B) :
    pair x y (a ⊗ₜ[K] b) = x a * y b := rfl

theorem pair_left (x : A →ₐ[K] K) (y : B →ₐ[K] K) :
    (pair x y).comp includeLeft = x :=
  lift_comp_includeLeft _ _ _

theorem pair_right (x : A →ₐ[K] K) (y : B →ₐ[K] K) :
    (pair x y).comp includeRight = y :=
  lift_comp_includeRight' _ _ _

theorem pair_eta (z : A ⊗[K] B →ₐ[K] K) :
    pair (z.comp includeLeft) (z.comp includeRight) = z := by
  apply Algebra.TensorProduct.ext
  · exact pair_left _ _
  · exact pair_right _ _

/-- The product of two families of characters. -/
noncomputable def box (x : I → A →ₐ[K] K) (y : J → B →ₐ[K] K) :
    I × J → A ⊗[K] B →ₐ[K] K :=
  fun ij => pair (x ij.1) (y ij.2)

theorem box_surjective {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K}
    (hx : Function.Surjective x) (hy : Function.Surjective y) :
    Function.Surjective (box x y) := by
  intro z
  obtain ⟨i, hi⟩ := hx (z.comp includeLeft)
  obtain ⟨j, hj⟩ := hy (z.comp includeRight)
  exact ⟨(i, j), (congrArg₂ pair hi hj).trans (pair_eta z)⟩

namespace Family

variable {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K}

theorem fst (y : J → B →ₐ[K] K) {p : I → Prop} (h : Family x p) :
    Family (box x y) (fun ij => p ij.1) :=
  Family.pullback (x := x) (box x y) (includeLeft : A →ₐ[K] A ⊗[K] B) Prod.fst
    (fun ij => pair_left (x ij.1) (y ij.2)) h

theorem snd (x : I → A →ₐ[K] K) {q : J → Prop} (h : Family y q) :
    Family (box x y) (fun ij => q ij.2) :=
  Family.pullback (x := y) (box x y) (includeRight : B →ₐ[K] A ⊗[K] B) Prod.snd
    (fun ij => pair_right (x ij.1) (y ij.2)) h

variable [IsAlgClosed K] [Algebra.FiniteType K B]

/-- An existential quantifier over a family covering all characters. -/
theorem exists_right (hy : Function.Surjective y) {p : I × J → Prop}
    (h : Family (box x y) p) : Family x (fun i => ∃ j, p (i, j)) := by
  have : Algebra.FinitePresentation K B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let f : A →ₐ[K] A ⊗[K] B := includeLeft
  have hf : f.FinitePresentation := by
    change (algebraMap A (A ⊗[K] B)).FinitePresentation
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  obtain ⟨S, hS, he⟩ := h.exists_spectrum
  have ht : Family id (fun z : A ⊗[K] B →ₐ[K] K => characterPrime z ∈ S) :=
    of_spectrum hS (fun _ => Iff.rfl)
  refine (project f hf x ht).congr ?_
  intro i
  constructor
  · rintro ⟨z, hz, hm⟩
    obtain ⟨j, hj⟩ := hy (z.comp includeRight)
    have heq : box x y (i, j) = z :=
      (congrArg₂ pair hz.symm hj).trans (pair_eta z)
    exact ⟨j, (he _).mpr (heq.symm ▸ hm)⟩
  · rintro ⟨j, hj⟩
    exact ⟨box x y (i, j), pair_left _ _, (he _).mp hj⟩

theorem forall_right (hy : Function.Surjective y) {p : I × J → Prop}
    (h : Family (box x y) p) : Family x (fun i => ∀ j, p (i, j)) := by
  refine (h.compl.exists_right hy).compl.congr ?_
  intro i
  simp only [not_exists, not_not]

end Family

end AlgebraicCurve.Constructible
