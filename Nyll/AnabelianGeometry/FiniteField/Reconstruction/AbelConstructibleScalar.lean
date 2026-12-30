/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelCharacterDiagonal

/-! # Piecewise rational functions of characters -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Algebra.TensorProduct
open scoped TensorProduct

variable {K A B I J : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Piecewise rational scalar functions, using the field convention for division at zero. -/
inductive Scalar (x : I → A →ₐ[K] K) : (I → K) → Prop where
  /-- A quotient of two regular coordinates. -/
  | fraction (a b : A) : Scalar x (fun i => x i a / x i b)
  /-- A function given by two formulas on complementary constructible sets. -/
  | branch {p : I → Prop} {f g h : I → K}
    (hp : Family x p) (hf : Scalar x f) (hg : Scalar x g)
    (h₁ : ∀ i, p i → h i = f i) (h₂ : ∀ i, ¬p i → h i = g i) : Scalar x h

namespace Scalar

variable {x : I → A →ₐ[K] K} {f g : I → K}

theorem congr (h : Scalar x f) (he : ∀ i, f i = g i) : Scalar x g := funext he ▸ h

theorem regular (x : I → A →ₐ[K] K) (a : A) : Scalar x (fun i => x i a) := by
  refine (fraction (x := x) a 1).congr ?_
  intro i
  rw [map_one, div_one]

theorem const (x : I → A →ₐ[K] K) (c : K) : Scalar x (fun _ => c) := by
  refine (regular x (algebraMap K A c)).congr ?_
  intro i
  rw [(x i).commutes, Algebra.algebraMap_self_apply]

theorem zero (h : Scalar x f) : Family x (fun i => f i = 0) := by
  induction h with
  | fraction a b =>
    exact ((Family.zero a).union (Family.zero b)).congr fun _ => div_eq_zero_iff.symm
  | branch hp _ _ h₁ h₂ ih ih' =>
    exact hp.branch ih ih' (fun i hi => by rw [h₁ i hi]) (fun i hi => by rw [h₂ i hi])

theorem inv (h : Scalar x f) : Scalar x (fun i => (f i)⁻¹) := by
  induction h with
  | fraction a b =>
    refine (fraction (x := x) b a).congr ?_
    intro i
    change x i b / x i a = (x i a / x i b)⁻¹
    rw [inv_div]
  | branch hp _ _ h₁ h₂ ih ih' =>
    exact branch hp ih ih' (fun i hi => congrArg Inv.inv (h₁ i hi))
      (fun i hi => congrArg Inv.inv (h₂ i hi))

theorem binary (μ : K → K → K)
    (h : ∀ a b c d, Scalar x (fun i => μ (x i a / x i b) (x i c / x i d)))
    (hf : Scalar x f) (hg : Scalar x g) : Scalar x (fun i => μ (f i) (g i)) := by
  induction hf with
  | fraction a b =>
    induction hg with
    | fraction c d => exact h a b c d
    | branch hp _ _ h₁ h₂ ih ih' =>
      exact branch hp ih ih' (fun i hi => by rw [h₁ i hi]) (fun i hi => by rw [h₂ i hi])
  | branch hp _ _ h₁ h₂ ih ih' =>
    exact branch hp ih ih' (fun i hi => by rw [h₁ i hi]) (fun i hi => by rw [h₂ i hi])

variable [CommRing B] [Algebra K B]

theorem pullback (y : J → B →ₐ[K] K) (φ : A →ₐ[K] B) (u : J → I)
    (hu : ∀ j, (y j).comp φ = x (u j)) (h : Scalar x f) : Scalar y (fun j => f (u j)) := by
  induction h with
  | fraction a b =>
    refine (fraction (φ a) (φ b)).congr ?_
    intro j
    exact congrArg₂ (· / ·) (DFunLike.congr_fun (hu j) a) (DFunLike.congr_fun (hu j) b)
  | branch hp _ _ h₁ h₂ ih ih' =>
    exact branch (hp.pullback y φ u hu) ih ih' (fun j => h₁ (u j)) (fun j => h₂ (u j))

theorem fst (y : J → B →ₐ[K] K) (h : Scalar x f) :
    Scalar (box x y) (fun ij => f ij.1) :=
  Scalar.pullback (x := x) (box x y) (includeLeft : A →ₐ[K] A ⊗[K] B) Prod.fst
    (fun ij => pair_left (x ij.1) (y ij.2)) h

theorem snd (y : J → B →ₐ[K] K) (h : Scalar x f) :
    Scalar (box y x) (fun ji => f ji.2) :=
  Scalar.pullback (x := x) (box y x) (includeRight : A →ₐ[K] B ⊗[K] A) Prod.snd
    (fun ji => pair_right (y ji.1) (x ji.2)) h

end Scalar

end AlgebraicCurve.Constructible
