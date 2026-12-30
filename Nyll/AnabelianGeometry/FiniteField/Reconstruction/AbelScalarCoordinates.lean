/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelScalarOperations

/-! # Substitution of constructible coordinates -/

@[expose] public section

namespace AlgebraicCurve.Constructible

open Polynomial

variable {K A B C I J U : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K} {z : U → C →ₐ[K] K}

/-- Every regular coordinate on the target pulls back to a piecewise rational scalar. -/
def Coordinates (x : I → A →ₐ[K] K) (y : J → B →ₐ[K] K) (u : I → J) : Prop :=
  ∀ b : B, Scalar x (fun i => y (u i) b)

variable {u : I → J} {v : J → U}

theorem Family.subst {p : J → Prop} (h : Family y p) (hu : Coordinates x y u) :
    Family x (fun i => p (u i)) := by
  induction h with
  | zero a => exact (hu a).zero
  | compl _ ih => exact ih.compl
  | inter _ _ ih ih' => exact ih.inter ih'
  | union _ _ ih ih' => exact ih.union ih'

theorem Scalar.subst {f : J → K} (h : Scalar y f) (hu : Coordinates x y u) :
    Scalar x (fun i => f (u i)) := by
  induction h with
  | fraction a b => exact (hu a).div (hu b)
  | branch hp _ _ h₁ h₂ ih ih' =>
    exact branch (hp.subst hu) ih ih' (fun i => h₁ (u i)) (fun i => h₂ (u i))

namespace Coordinates

theorem const (x : I → A →ₐ[K] K) (y : J → B →ₐ[K] K) (j : J) :
    Coordinates x y (fun _ => j) :=
  fun b => Scalar.const x (y j b)

theorem identity (x : I → A →ₐ[K] K) : Coordinates x x id := Scalar.regular x

theorem comp (hv : Coordinates y z v) (hu : Coordinates x y u) :
    Coordinates x z (fun i => v (u i)) :=
  fun c => (hv c).subst hu

theorem fst (x : I → A →ₐ[K] K) (y : J → B →ₐ[K] K) :
    Coordinates (box x y) x Prod.fst :=
  fun a => (Scalar.regular x a).fst y

theorem snd (x : I → A →ₐ[K] K) (y : J → B →ₐ[K] K) :
    Coordinates (box x y) y Prod.snd :=
  fun b => (Scalar.regular y b).snd x

theorem prod {w : I → U} (hu : Coordinates x y u) (hw : Coordinates x z w) :
    Coordinates x (box y z) (fun i => (u i, w i)) := by
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul b c => exact (hu b).mul (hw c)
  | add b c ih ih' =>
    exact (ih.add ih').congr fun i => (map_add (box y z (u i, w i)) b c).symm

theorem of_scalar {f : I → K} (h : Scalar x f) : Coordinates x (line K) f := by
  intro a
  induction a using Polynomial.induction_on with
  | C a =>
    refine (Scalar.const x a).congr ?_
    intro i
    change a = aeval (f i) (Polynomial.C a)
    rw [aeval_C, Algebra.algebraMap_self_apply]
  | add b c ih ih' =>
    exact (ih.add ih').congr fun i => (map_add (line K (f i)) b c).symm
  | monomial n a _ =>
    refine ((Scalar.const x a).mul (h.pow (n + 1))).congr ?_
    intro i
    change a * f i ^ (n + 1) = aeval (f i) (Polynomial.C a * X ^ (n + 1))
    rw [map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_self_apply]

end Coordinates

end AlgebraicCurve.Constructible
