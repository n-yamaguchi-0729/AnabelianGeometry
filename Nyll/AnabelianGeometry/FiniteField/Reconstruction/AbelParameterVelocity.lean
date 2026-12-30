/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Ideal.Operations
public import Nyll.SchemeTheory.RingTheory.Smooth.CotangentLifts

/-! # An affine uniformizer supplies an actual coordinate on dual-number lifts -/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RelPicard

universe u

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]

/-- Algebra maps to the dual numbers with a fixed specialization. -/
abbrev AffineLifts (π : A →ₐ[K] K) :=
  {x : A →ₐ[K] DualNumber K // ∀ a, (x a).fst = π a}

variable {π : A →ₐ[K] K} {t : A}

/-- The generator of the augmentation ideal vanishes at the specified point. -/
theorem parameter_vanishes (h : RingHom.ker π.toRingHom = Ideal.span {t}) : π t = 0 :=
  show t ∈ RingHom.ker π.toRingHom from h.symm ▸ Ideal.mem_span_singleton_self t

theorem affineParameter_lift_injective (h : RingHom.ker π.toRingHom = Ideal.span {t}) :
    Function.Injective fun x : AffineLifts π => (x.val t).snd := by
  intro x y he
  change (x.val t).snd = (y.val t).snd at he
  apply Subtype.ext
  apply AlgHom.ext
  intro a
  apply TrivSqZeroExt.ext ((x.property a).trans (y.property a).symm)
  have ha : a - algebraMap K A (π a) ∈ RingHom.ker π.toRingHom := by
    rw [RingHom.mem_ker, map_sub]
    change π a - π (algebraMap K A (π a)) = 0
    rw [π.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [h, Ideal.mem_span_singleton] at ha
  obtain ⟨b, hb⟩ := ha
  rw [sub_eq_iff_eq_add.mp hb, map_add, map_add, x.val.commutes, y.val.commutes, map_mul,
    map_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, DualNumber.snd_mul,
    DualNumber.snd_mul, x.property, y.property, parameter_vanishes h, zero_mul, zero_mul,
    he, x.property, y.property]

theorem affineParameter_lift_surjective (h : RingHom.ker π.toRingHom = Ideal.span {t})
    (hn : t ∉ RingHom.ker π.toRingHom ^ 2) :
    Function.Surjective fun x : AffineLifts π => (x.val t).snd := by
  let I := RingHom.ker π.toRingHom
  let u : I := ⟨t, parameter_vanishes h⟩
  have hu : I.toCotangent u ≠ 0 := fun hz => hn ((I.toCotangent_eq_zero u).mp hz)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hu
  intro v
  obtain ⟨x, ⟨hx, hv⟩, _⟩ := AlgHom.existsUnique_lift_trivSqZeroExt_of_cotangent_linearMap
    π (v • f)
  refine ⟨⟨x, hx⟩, (hv u).trans ?_⟩
  rw [LinearMap.smul_apply, hf, smul_eq_mul, mul_one]

/-- The tangent coordinate is evaluation of the linear coefficient on the parameter. -/
def affineVelocity (h : RingHom.ker π.toRingHom = Ideal.span {t})
    (hn : t ∉ RingHom.ker π.toRingHom ^ 2) :
    AffineLifts π ≃ K :=
  Equiv.ofBijective (fun x => (x.val t).snd)
    ⟨affineParameter_lift_injective h, affineParameter_lift_surjective h hn⟩

/-- In a domain the generator of a nonzero principal augmentation ideal has exact order one. -/
theorem parameter_not_square [IsDomain A] (h : RingHom.ker π.toRingHom = Ideal.span {t})
    (ht : t ≠ 0) : t ∉ RingHom.ker π.toRingHom ^ 2 := by
  intro he
  rw [h, Ideal.span_singleton_pow, pow_two, Ideal.mem_span_singleton] at he
  obtain ⟨u, hu⟩ := he
  have e : 1 = t * u := mul_left_cancel₀ ht (by rw [mul_one, ← mul_assoc, ← hu])
  have ez := congrArg π e
  rw [map_one, map_mul, parameter_vanishes h, zero_mul] at ez
  exact one_ne_zero ez

end AlgebraicGeometry.RelPicard
