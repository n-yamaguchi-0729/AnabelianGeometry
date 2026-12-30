/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelLinearFamily

/-! # Constructibility of linear conditions -/

public section

namespace AlgebraicCurve.Constructible.LinearFamily

variable {K A I V : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] {x : I → A →ₐ[K] K} {f g : I → V}

private theorem zero_finite [Module.Finite K V] (hf : LinearFamily x f) :
    Family x (fun i => f i = 0) := by
  let b := Module.finBasis K V
  refine (Family.all (fun j => (hf.coord (b.coord j)).zero)).congr ?_
  intro i
  constructor
  · intro h
    have he := b.sum_repr (f i)
    have hz (j) : b.repr (f i) j = 0 := h j
    rw [Finset.sum_eq_zero (fun j _ => by rw [hz, zero_smul])] at he
    exact he.symm
  · intro h j
    rw [h, map_zero]

theorem zero (hf : LinearFamily x f) : Family x (fun i => f i = 0) := by
  obtain ⟨U, hu, hm⟩ := hf.bounded
  have : Module.Finite K U := Module.Finite.iff_fg.mpr hu
  let u : I → U := fun i => ⟨f i, hm i⟩
  have hu' : LinearFamily x u := to_submodule hf
  exact hu'.zero_finite.congr fun _ =>
    ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩

theorem equal (hf : LinearFamily x f) (hg : LinearFamily x g) :
    Family x (fun i => f i = g i) :=
  (hf.sub hg).zero.congr fun _ => sub_eq_zero

theorem mem (hf : LinearFamily x f) (U : Submodule K V) :
    Family x (fun i => f i ∈ U) :=
  (hf.map U.mkQ).zero.congr fun _ => Submodule.Quotient.mk_eq_zero _

variable {F : Type*} [Field F] [Algebra K F]

theorem mul {f g : I → F} (hf : LinearFamily x f) (hg : LinearFamily x g) :
    LinearFamily x (fun i => f i * g i) := by
  induction hf with
  | const a => exact hg.map (LinearMap.mul K F a)
  | add _ _ ih ih' => exact (ih.add ih').congr fun _ => (add_mul _ _ _).symm
  | smul _ hc ih => exact (ih.smul hc).congr fun _ => (smul_mul_assoc _ _ _).symm

theorem pow {f : I → F} (hf : LinearFamily x f) (n : ℕ) :
    LinearFamily x (fun i => f i ^ n) := by
  induction n with
  | zero => exact (const (x := x) 1).congr fun _ => (pow_zero _).symm
  | succ n ih => exact (ih.mul hf).congr fun _ => (pow_succ _ n).symm

end AlgebraicCurve.Constructible.LinearFamily
