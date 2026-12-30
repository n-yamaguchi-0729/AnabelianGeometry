/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Valuation Subring Residue Valuation Subring
-/

@[expose] public section

namespace ValuationSubring

open IsLocalRing

variable {L : Type*} [Field L]

/--
The valuation subring of the residue field obtained as the image of the smaller valuation ring.
-/
noncomputable def residueValuationSubring (A S : ValuationSubring L) (h : A ≤ S) :
    ValuationSubring (ResidueField S) :=
  ValuationSubring.ofSubring ((residue S).comp (A.inclusion S h)).range <| by
    intro x
    obtain ⟨s, rfl⟩ := residue_surjective x
    by_cases hzero : residue S s = 0
    · rw [hzero]
      exact Or.inl (Subring.zero_mem (((residue S).comp (A.inclusion S h)).range))
    rcases A.mem_or_inv_mem (s : L) with hs | hs
    · exact Or.inl ⟨⟨s, hs⟩, rfl⟩
    right
    have hsS : (s : L)⁻¹ ∈ S := h hs
    have hne : (s : L) ≠ 0 := by
      intro he
      apply hzero
      rw [show s = 0 from Subtype.ext he, map_zero]
    refine ⟨⟨(s : L)⁻¹, hs⟩, ?_⟩
    change residue S (⟨(s : L)⁻¹, hsS⟩ : S) = (residue S s)⁻¹
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, show (⟨(s : L)⁻¹, hsS⟩ : S) * s = 1 from
      Subtype.ext (inv_mul_cancel₀ hne), map_one]

/-- The residue homomorphism from the smaller valuation ring onto its image in the residue field. -/
noncomputable def toResidueValuationSubring (A S : ValuationSubring L) (h : A ≤ S) :
    A →+* A.residueValuationSubring S h :=
  ((residue S).comp (A.inclusion S h)).rangeRestrict

variable (A S : ValuationSubring L) (h : A ≤ S)

theorem mem_residueValuationSubring_iff {x : ResidueField S} :
    x ∈ A.residueValuationSubring S h ↔ ∃ a : A, residue S (A.inclusion S h a) = x :=
  Iff.rfl
@[simp]
theorem coe_toResidueValuationSubring (a : A) :
    (A.toResidueValuationSubring S h a : ResidueField S) = residue S (A.inclusion S h a) :=
  rfl

theorem toResidueValuationSubring_surjective :
    Function.Surjective (A.toResidueValuationSubring S h) :=
  RingHom.rangeRestrict_surjective ((residue S).comp (A.inclusion S h))

instance isLocalHom_toResidueValuationSubring : IsLocalHom (A.toResidueValuationSubring S h) :=
  IsLocalHom.of_surjective _ (A.toResidueValuationSubring_surjective S h)

/-- The residue valuation detects the maximal ideal of the finer valuation ring. -/
theorem residueValuationSubring_valuation_lt_one_iff (a : A) :
    (A.residueValuationSubring S h).valuation (IsLocalRing.residue S (A.inclusion S h a)) < 1 ↔
      A.valuation (a : L) < 1 := by
  let B := A.residueValuationSubring S h
  let f := A.toResidueValuationSubring S h
  change B.valuation (f a : ResidueField S) < 1 ↔ A.valuation (a : L) < 1
  rw [← B.valuation_lt_one_iff (f a), ← A.valuation_lt_one_iff a]
  change a ∈ (IsLocalRing.maximalIdeal B).comap f ↔ _
  rw [IsLocalRing.maximalIdeal_comap f]

theorem ker_toResidueValuationSubring :
    RingHom.ker (A.toResidueValuationSubring S h) = A.idealOfLE S h := by
  change RingHom.ker (((residue S).comp (A.inclusion S h)).rangeRestrict) = _
  rw [RingHom.ker_rangeRestrict, ← RingHom.comap_ker, ker_residue, idealOfLE]

end ValuationSubring
