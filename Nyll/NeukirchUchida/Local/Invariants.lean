/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitEquiv
public import Nyll.NeukirchUchida.Local.UnitInteger
public import Nyll.NeukirchUchida.Local.UnitResidue

/-! # Local arithmetic invariants from upper ramification -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

/-- The normalized values of every rational integer can be read off from
the upper filtration and the group operation. -/
theorem PreservesUpper.valuation_natCast (h : PreservesUpper φ) (n : ℕ) :
    localIntegerValuation K n = localIntegerValuation L n :=
  integer_value_eq h.unitEquiv h.unitEquiv_principal n

/-- A filtered group isomorphism determines the characteristic of the
local field, including the distinction between equal and mixed characteristic. -/
theorem PreservesUpper.ringChar_eq (h : PreservesUpper φ) : ringChar K = ringChar L := by
  have : CharP L (ringChar K) := by
    constructor
    intro n
    rw [← (localIntegerValuation L).zero_iff, ← h.valuation_natCast,
      (localIntegerValuation K).zero_iff, CharP.cast_eq_zero_iff K (ringChar K)]
  exact (ringChar.eq L (ringChar K)).symm

/-- The size of the residue field is recovered using the first two
integral steps of the abelianized filtration. -/
theorem PreservesUpper.residue_card (h : PreservesUpper φ) :
    Nat.card 𝓀[K] = Nat.card 𝓀[L] :=
  residue_card_of_principal h.unitEquiv (h.unitEquiv_principal 1)

/-- Recovery of the residue field up to isomorphism. -/
theorem PreservesUpper.residue_equiv (h : PreservesUpper φ) :
    Nonempty (𝓀[K] ≃+* 𝓀[L]) :=
  residue_equiv_of_card h.residue_card

/-- The residue characteristic is determined as well. -/
theorem PreservesUpper.residueChar_eq (h : PreservesUpper φ) :
    ringChar 𝓀[K] = ringChar 𝓀[L] := by
  obtain ⟨e⟩ := h.residue_equiv
  have := e.toRingHom.charP e.injective (ringChar 𝓀[L])
  exact ringChar.eq 𝓀[K] (ringChar 𝓀[L])

end Nyll.NeukirchUchida.Local
