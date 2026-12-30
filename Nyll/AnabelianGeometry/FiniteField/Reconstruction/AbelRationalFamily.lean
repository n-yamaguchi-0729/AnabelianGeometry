/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelLinearConditions

/-! # Rational functions in constructible families -/

@[expose] public section

namespace AlgebraicCurve.Constructible

variable {K F A I B J : Type*} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K} {f g : I → F}

/-- A moving rational function is a quotient of two finite linear families.
Its denominator is nonzero as a function at each parameter. -/
def RationalFamily (x : I → A →ₐ[K] K) (f : I → F) : Prop :=
  ∃ a b : I → F, LinearFamily x a ∧ LinearFamily x b ∧ ∀ i, b i ≠ 0 ∧ f i * b i = a i

theorem LinearFamily.rational (h : LinearFamily x f) : RationalFamily x f :=
  ⟨f, fun _ => 1, h, .const 1, fun _ => ⟨one_ne_zero, mul_one _⟩⟩

namespace RationalFamily

theorem const (x : I → A →ₐ[K] K) (c : F) : RationalFamily x (fun _ => c) :=
  (LinearFamily.const c).rational

theorem congr (hf : RationalFamily x f) (he : ∀ i, f i = g i) : RationalFamily x g :=
  funext he ▸ hf

theorem subst (hf : RationalFamily x f) {u : J → I} (hu : Coordinates y x u) :
    RationalFamily y (fun j => f (u j)) := by
  obtain ⟨a, b, ha, hb, he⟩ := hf
  exact ⟨_, _, ha.subst hu, hb.subst hu, fun j => he (u j)⟩

theorem zero (hf : RationalFamily x f) : Family x (fun i => f i = 0) := by
  obtain ⟨a, b, ha, _, he⟩ := hf
  refine ha.zero.congr ?_
  intro i
  change a i = 0 ↔ f i = 0
  rw [← (he i).2, mul_eq_zero, or_iff_left (he i).1]

theorem add (hf : RationalFamily x f) (hg : RationalFamily x g) :
    RationalFamily x (fun i => f i + g i) := by
  obtain ⟨a, b, ha, hb, he⟩ := hf
  obtain ⟨c, d, hc, hd, he'⟩ := hg
  refine ⟨_, _, (ha.mul hd).add (hc.mul hb), hb.mul hd, fun i =>
    ⟨mul_ne_zero (he i).1 (he' i).1, ?_⟩⟩
  change (f i + g i) * (b i * d i) = a i * d i + c i * b i
  rw [← (he i).2, ← (he' i).2]
  ring

theorem neg (hf : RationalFamily x f) : RationalFamily x (fun i => -f i) := by
  obtain ⟨a, b, ha, hb, he⟩ := hf
  refine ⟨_, _, ha.neg, hb, fun i => ⟨(he i).1, ?_⟩⟩
  change -f i * b i = -a i
  rw [neg_mul, (he i).2]

theorem sub (hf : RationalFamily x f) (hg : RationalFamily x g) :
    RationalFamily x (fun i => f i - g i) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm

theorem mul (hf : RationalFamily x f) (hg : RationalFamily x g) :
    RationalFamily x (fun i => f i * g i) := by
  obtain ⟨a, b, ha, hb, he⟩ := hf
  obtain ⟨c, d, hc, hd, he'⟩ := hg
  refine ⟨_, _, ha.mul hc, hb.mul hd, fun i =>
    ⟨mul_ne_zero (he i).1 (he' i).1, ?_⟩⟩
  change f i * g i * (b i * d i) = a i * c i
  rw [mul_mul_mul_comm, (he i).2, (he' i).2]

theorem equal (hf : RationalFamily x f) (hg : RationalFamily x g) :
    Family x (fun i => f i = g i) :=
  (hf.sub hg).zero.congr fun _ => sub_eq_zero

end RationalFamily

end AlgebraicCurve.Constructible
