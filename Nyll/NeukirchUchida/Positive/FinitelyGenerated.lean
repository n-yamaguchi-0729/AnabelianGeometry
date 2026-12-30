/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Realization
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedPositiveChar

/-! # The Isom theorem without a choice of finite fields of definition -/

public section

namespace Nyll.NeukirchUchida.Positive

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    [Field.FG K] [Field.FG L] [Infinite K]
    (hK : ringChar K ≠ 0) (hL : ringChar L ≠ 0)

local notation "P" => perfectClosure K A
local notation "Q" => perfectClosure L B

include hK hL

/-- A prescribed continuous comparison determines its lifts as a single
Frobenius orbit. The characteristic of the target need not be specified. -/
theorem realization_of_fg (φ : Gal(A/K) ≃ₜ* Gal(B/L)) :
    ∃ e : B ≃+* A, ∀ f : B ≃+* A,
      (∀ (g : Gal(A/K)) (x : B), φ g x = f.symm (g (f x))) ↔
        (frobeniusSetoid (ringChar K) B A).r e f := by
  have : Fact (ringChar K).Prime :=
    ⟨(CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hK⟩
  have : Finite (⊥ : Subfield K) := FieldTheory.finite_primeSubfield_of_ringChar_ne_zero K hK
  have : Finite (⊥ : Subfield L) := FieldTheory.finite_primeSubfield_of_ringChar_ne_zero L hL
  have : Algebra.EssFiniteType (⊥ : Subfield K) K := Field.fg_iff_essFiniteType.mp inferInstance
  have : Algebra.EssFiniteType (⊥ : Subfield L) L := Field.fg_iff_essFiniteType.mp inferInstance
  exact realization_frobenius (⊥ : Subfield K) (⊥ : Subfield L) (ringChar K) φ

/-- The lift also identifies the characteristics of the original fields. -/
theorem ringChar_eq_of_fg (φ : Gal(A/K) ≃ₜ* Gal(B/L)) : ringChar K = ringChar L := by
  obtain ⟨e, -⟩ := realization_of_fg hK hL φ
  have : CharP A (ringChar K) :=
    charP_of_injective_ringHom (algebraMap K A).injective (ringChar K)
  have : CharP B (ringChar K) := e.toRingHom.charP e.injective (ringChar K)
  have : CharP L (ringChar K) := (algebraMap L B).charP (algebraMap L B).injective (ringChar K)
  exact (ringChar.eq L (ringChar K)).symm

/-- For infinite finitely generated fields of positive characteristic the
existence of an isomorphism of absolute groups detects precisely the
existence of an isomorphism of perfections. -/
theorem nonempty_iso_iff_of_fg :
    Nonempty (Gal(A/K) ≃ₜ* Gal(B/L)) ↔ Nonempty (Q ≃+* P) := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨e, he⟩ := realization_of_fg hK hL φ
    exact ⟨base φ e ((he e).mpr ⟨0, 0, fun _ ↦ rfl⟩)⟩
  rintro ⟨τ⟩
  exact ⟨(toOuter τ).out⟩

end Nyll.NeukirchUchida.Positive
