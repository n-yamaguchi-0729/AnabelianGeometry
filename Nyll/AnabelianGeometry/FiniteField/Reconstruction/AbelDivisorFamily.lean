/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelOrderValues

/-! # Constructible families of divisors -/

@[expose] public section

universe u

namespace AlgebraicCurve.Constructible

open Divisor

variable {K F I A J B : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {x : I → A →ₐ[K] K} {y : J → B →ₐ[K] K}

/-- Divisors with bounded positive and negative parts, whose multiplicities can
be tested after an arbitrary constructible change of parameters. -/
structure DivisorFamily (x : I → A →ₐ[K] K) (D : I → Divisor K F) : Prop where
  /-- One bound for the degree of an effective majorant of each absolute value. -/
  bound : ∃ m : ℤ, ∀ i, ∃ U : Divisor K F, |D i| ≤ U ∧ U.degree ≤ m
  /-- The multiplicity at every moving point has finite constructible fibers. -/
  coeff : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
    (v : J → I) (P : J → Place K F), Coordinates y x v → PointFamily y P →
      FiniteValues y (fun j => D (v j) (P j))

namespace DivisorFamily

variable {D E : I → Divisor K F}

theorem const (x : I → A →ₐ[K] K) (T : Divisor K F) :
    DivisorFamily x (fun _ => T) :=
  ⟨⟨degree |T|, fun _ => ⟨|T|, le_rfl, le_rfl⟩⟩, fun _ _ _ hp => hp.coeff T⟩

theorem congr (h : DivisorFamily x D) (he : ∀ i, D i = E i) : DivisorFamily x E :=
  funext he ▸ h

theorem subst (h : DivisorFamily x D) {v : J → I} (hv : Coordinates y x v) :
    DivisorFamily y (fun j => D (v j)) := by
  obtain ⟨m, hm⟩ := h.bound
  exact ⟨⟨m, fun j => hm (v j)⟩,
    fun t P ht hp => h.coeff (fun k => v (t k)) P (hv.comp ht) hp⟩

theorem neg (h : DivisorFamily x D) : DivisorFamily x (fun i => -D i) := by
  obtain ⟨m, hm⟩ := h.bound
  refine ⟨⟨m, ?_⟩, ?_⟩
  · intro i
    obtain ⟨U, hu, hd⟩ := hm i
    exact ⟨U, (abs_neg _).trans_le hu, hd⟩
  · intro J B _ _ y v P hv hp
    exact ((h.coeff v P hv hp).map Neg.neg).congr fun _ => (neg_apply _ _).symm

theorem add (h : DivisorFamily x D) (h' : DivisorFamily x E) :
    DivisorFamily x (fun i => D i + E i) := by
  obtain ⟨m, hm⟩ := h.bound
  obtain ⟨n, hn⟩ := h'.bound
  refine ⟨⟨m + n, ?_⟩, ?_⟩
  · intro i
    obtain ⟨U, hu, hd⟩ := hm i
    obtain ⟨V, hv, he⟩ := hn i
    exact ⟨U + V, (abs_add_le _ _).trans (add_le_add hu hv),
      (map_add degree U V).trans_le (add_le_add hd he)⟩
  · intro J B _ _ y v P hv hp
    exact ((h.coeff v P hv hp).combine (h'.coeff v P hv hp) (· + ·)).congr
      fun _ => (add_apply _ _ _).symm

theorem sub (h : DivisorFamily x D) (h' : DivisorFamily x E) :
    DivisorFamily x (fun i => D i - E i) :=
  (h.add h'.neg).congr fun _ => (sub_eq_add_neg _ _).symm

variable [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]

theorem point (R : Place K F) {P : I → Place K F} (hP : PointFamily x P) :
    DivisorFamily x (fun i => Finsupp.single (P i) 1) := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · intro i
    refine ⟨Finsupp.single (P i) 1,
      (abs_of_nonneg (Finsupp.single_nonneg.mpr zero_le_one)).le, ?_⟩
    rw [degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  · intro J B _ _ y v Q hv hQ
    refine FiniteValues.branch (hQ.equal R (hP.subst hv))
      (FiniteValues.const y 1) (FiniteValues.const y 0) ?_ ?_
    · intro j hj
      change Finsupp.single (P (v j)) (1 : ℤ) (Q j) = 1
      rw [hj, Finsupp.single_eq_same]
    · exact fun _ hj => Finsupp.single_eq_of_ne hj

end DivisorFamily

end AlgebraicCurve.Constructible
