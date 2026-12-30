/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelDivisorTransport
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelSectionFractions

/-! # Quantifying over the section space of a moving divisor -/

public section

universe u

namespace AlgebraicCurve.Constructible.DivisorFamily

open Divisor

variable {K F I A : Type u} [Field K] [Field F] [Algebra K F]
  [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
  {D E : I → Divisor K F}

theorem exists_in_space (R : Place K F) (hd : DivisorFamily x D)
    {p : I → F → Prop}
    (h : ∀ {J B : Type u} [CommRing B] [Algebra K B] {y : J → B →ₐ[K] K}
      (v : J → I) (f : J → F), Coordinates y x v → RationalFamily y f →
        Family y (fun j => p (v j) (f j))) :
    Family x (fun i => ∃ f ∈ LSpace (D i), p i f) := by
  obtain ⟨M, hm⟩ := hd.exists_fraction R
  have h' : Family x (fun i => ∃ a b : LSpace M,
      a.val / b.val ∈ LSpace (D i) ∧ p i (a.val / b.val)) := by
    apply Family.exists_section R M
    intro J B _ _ y v a hv ha
    apply Family.exists_section R M
    intro L C _ _ z w b hw hb
    have hf := (ha.value.subst hw).div hb.value
    have hu := hv.comp hw
    exact (hf.mem_lSpace R (hd.subst hu)).inter (h _ _ hu hf)
  refine h'.congr ?_
  intro i
  constructor
  · rintro ⟨a, b, hf, hp⟩
    exact ⟨_, hf, hp⟩
  · rintro ⟨f, hf, hp⟩
    obtain ⟨a, b, rfl⟩ := hm i f hf
    exact ⟨a, b, hf, hp⟩

/-- Principality of an arbitrary divisor in the family. -/
theorem principal (R : Place K F) (hd : DivisorFamily x D) :
    Family x (fun i => IsPrincipal (D i)) := by
  have h : Family x (fun i => ∃ f ∈ LSpace (-D i), f ≠ 0 ∧ D i = divOf f) := by
    apply hd.neg.exists_in_space R
    intro J B _ _ y v f hv hf
    exact hf.zero.compl.inter ((hd.subst hv).equal R (hf.divisor R))
  refine h.congr ?_
  intro i
  rw [isPrincipal_iff_eq_divOf]
  constructor
  · rintro ⟨f, _, hn, he⟩
    exact ⟨f, hn, he⟩
  · rintro ⟨f, hn, he⟩
    refine ⟨f, (effective_divOf_add_iff hn).mp ?_, hn, he⟩
    rw [← he, add_neg_cancel]

theorem complete_system (R : Place K F) (hd : DivisorFamily x D) (he : DivisorFamily x E) :
    Family x (fun i => E i ∈ completeLinearSystem (D i)) :=
  (he.nonneg R).inter ((he.sub hd).principal R)

end AlgebraicCurve.Constructible.DivisorFamily
