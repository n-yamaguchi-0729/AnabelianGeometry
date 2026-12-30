/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Rings.FractionField
public import Nyll.GaloisCohomology.HilbertianFields.RationalNumbers.Hilbertian

/-!
# Integral parameters in finitely generated fields of characteristic zero

Hilbert's theorem over the rational numbers gives ordinary integral
specializations over every finitely generated extension of the rationals.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField

/-- The integers supply simultaneous parameters for all separable Hilbert
sets over the rational numbers. -/
theorem isHilbertianOver_int_rat : IsHilbertianOver ℤ ℚ :=
  isHilbertianOver_of_no_root fun _ _ => exists_int_eval_no_root_rat

/-- The ring of integers is Hilbertian. -/
theorem isHilbertianRing_int : IsHilbertianRing ℤ :=
  isHilbertianRing_iff.mpr isHilbertianOver_int_rat

/-- A finitely generated field is finitely generated over any of its
subfields, with no restriction on the characteristic. -/
theorem essFiniteType_of_fg (K E : Type*) [Field K] [Field E] [Algebra K E] [Field.FG E] :
    Algebra.EssFiniteType K E := by
  obtain ⟨s, hs⟩ := Field.FG.finitely_generated (L := E)
  refine fg_top_iff.mp ⟨s, top_unique ?_⟩
  have h : Subfield.closure (s : Set E) ≤ (adjoin K (s : Set E)).toSubfield :=
    Subfield.closure_le.mpr (subset_adjoin K _)
  rw [hs] at h
  exact h

/-- All parameters over a finitely generated field of characteristic
zero can be taken in the image of the ordinary integers. -/
theorem isHilbertianOver_int_of_fg (E : Type*) [Field E] [CharZero E] [Field.FG E] :
    IsHilbertianOver ℤ E := by
  have := essFiniteType_of_fg ℚ E
  exact isHilbertianOver_int_rat.finiteType

/-- Every finitely generated field of characteristic zero is Hilbertian. -/
theorem isHilbertian_of_fg (E : Type*) [Field E] [CharZero E] [Field.FG E] :
    IsHilbertian E :=
  (isHilbertianOver_int_of_fg E).isHilbertian

end HilbertianFields
