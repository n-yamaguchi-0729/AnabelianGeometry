/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SectionBounds
public import Nyll.AnabelianGeometry.FiniteField.Reconstruction.AbelMovingSections

/-! # Dimension conditions for moving divisors -/

public section

universe u

namespace AlgebraicCurve.Constructible.DivisorFamily

open Filter Divisor LSpace

variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K]

local notation "pt[" v "]" => Finsupp.single v (1 : ℤ)

private theorem ell_step (R : Place K F) (D : Divisor K F) (n : ℕ) :
    n + 1 ≤ ell D ↔ ∃ P, n ≤ ell (D - pt[P]) ∧
      ∃ f ∈ LSpace D, f ∉ LSpace (D - pt[P]) := by
  have : Module.Finite K (LSpace D) := finite_sections R D
  constructor
  · intro h
    have : Infinite (Place K F) := IsCurveOver.infinite_places R
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < ell D by omega)
    have hn : f.val ≠ 0 := fun he => hf (Subtype.ext he)
    obtain ⟨P, hp⟩ := (divOf (K := K) f.val + D).support.eventually_cofinite_notMem.exists
    have he := ell_le_ell_sub_single_add_deg D P
    rw [IsCurveOver.deg_eq_one_of_isAlgClosed] at he
    refine ⟨P, by omega, f.val, f.property, ?_⟩
    rw [← evalAtPoint_zero_iff P f, evalAtPoint_zero_iff_pos P hn,
      Finsupp.notMem_support_iff.mp hp]
    exact lt_irrefl 0
  · rintro ⟨P, h, f, hf, hn⟩
    have hlt : ell (D - pt[P]) < ell D :=
      Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (lSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)))
          (fun hle => hn (hle hf)))
    omega

variable [Algebra.EssFiniteType K F]

private theorem ell_lower_aux (R : Place K F) (n : ℕ) :
    ∀ {I A : Type u} [CommRing A] [Algebra K A] {x : I → A →ₐ[K] K}
      {D : I → Divisor K F}, DivisorFamily x D → Family x (fun i => n ≤ ell (D i)) := by
  induction n with
  | zero =>
    intro I A _ _ x D _
    exact (Family.const x True).congr fun _ => iff_of_true trivial (Nat.zero_le _)
  | succ n ih =>
    intro I A _ _ x D hd
    have h : Family x (fun i => ∃ P, n ≤ ell (D i - pt[P]) ∧
        ∃ f ∈ LSpace (D i), f ∉ LSpace (D i - pt[P])) := by
      apply Family.exists_point R
      intro J B _ _ y v P hv hp
      have hD := hd.subst hv
      have hE := hD.sub (point R hp)
      refine (ih hE).inter ?_
      apply hD.exists_in_space R
      intro L C _ _ z w f hw hf
      exact (hf.mem_lSpace R (hE.subst hw)).compl
    exact h.congr fun i => (ell_step R (D i) n).symm

variable {I A : Type u} [CommRing A] [Algebra K A]
  {x : I → A →ₐ[K] K} {D : I → Divisor K F}

theorem ell_lower (R : Place K F) (h : DivisorFamily x D) (n : ℕ) :
    Family x (fun i => n ≤ ell (D i)) :=
  ell_lower_aux R n h

theorem ell_eq (R : Place K F) (h : DivisorFamily x D) (n : ℕ) :
    Family x (fun i => ell (D i) = n) := by
  refine ((h.ell_lower R n).inter (h.ell_lower R (n + 1)).compl).congr ?_
  intro i
  omega

end AlgebraicCurve.Constructible.DivisorFamily
