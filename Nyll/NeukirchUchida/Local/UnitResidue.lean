/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueUnits
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # The residue field from the zeroth and first unit groups -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField WithZero
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

private theorem residue_units_card (K : Type*) [Field K] [ValuativeRel K] :
    Nat.card (𝒪[K]ˣ ⧸ principalUnits K 1) = Nat.card 𝓀[K] - 1 := by
  rw [principalUnits_one_eq_ker_integerUnitsToResidueUnits]
  let e := (QuotientGroup.quotientKerEquivOfSurjective _
    (integerUnitsToResidueUnits_surjective K)).trans (residueUnitsConcreteEquiv K)
  exact (Nat.card_congr e.toEquiv).trans (Nat.card_units 𝓀[K])

/-- Counting the residue units and restoring zero determines the residue
cardinality, including the case of two elements. -/
theorem residue_card_of_principal (f : 𝒪[K]ˣ ≃* 𝒪[L]ˣ)
    (hf : ∀ x : 𝒪[K]ˣ, x ∈ principalUnits K 1 ↔ f x ∈ principalUnits L 1) :
    Nat.card 𝓀[K] = Nat.card 𝓀[L] := by
  have h : (principalUnits K 1).map f.toMonoidHom = principalUnits L 1 := by
    ext y
    rw [Subgroup.mem_map_equiv, hf, f.apply_symm_apply]
  have hc := Nat.card_congr (QuotientGroup.congr _ _ f h).toEquiv
  rw [residue_units_card, residue_units_card] at hc
  have hK : 0 < Nat.card 𝓀[K] := Nat.card_pos
  have hL : 0 < Nat.card 𝓀[L] := Nat.card_pos
  omega

/-- The residue fields are isomorphic. This asserts existence, without
specifying a choice of Frobenius on the residue field. -/
theorem residue_equiv_of_card (hc : Nat.card 𝓀[K] = Nat.card 𝓀[L]) :
    Nonempty (𝓀[K] ≃+* 𝓀[L]) := by
  let := Fintype.ofFinite 𝓀[K]
  let := Fintype.ofFinite 𝓀[L]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  exact ⟨FiniteField.ringEquivOfCardEq hc⟩

end Nyll.NeukirchUchida.Local
