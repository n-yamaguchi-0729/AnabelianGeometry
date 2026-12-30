/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Invariants
public import Nyll.NeukirchUchida.Local.Compact
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.EqualCharacteristicLaurent

/-! # Reconstruction of the underlying local field in positive characteristic -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF.EqualCharacteristicLaurent
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

private theorem laurent_congr {k l : Type*} [Field k] [Field l] (f : k ≃+* l) :
    Nonempty (LaurentSeries k ≃+* LaurentSeries l) := by
  let e := RingEquiv.ofBijective (PowerSeries.map f.toRingHom)
    ⟨PowerSeries.map_injective _ f.injective, PowerSeries.map_surjective _ f.surjective⟩
  exact ⟨IsFractionRing.ringEquivOfRingEquiv e⟩

/-- Choice of a uniformizer identifies a local field of positive characteristic
with Laurent series over its own residue field. -/
theorem laurent_equiv (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    Nonempty (LaurentSeries 𝓀[K] ≃+* K) := by
  let F := localCompleteDVF K
  let : Finite F.residueField := inferInstanceAs (Finite 𝓀[K])
  let := Fintype.ofFinite F.residueField
  have : CharP F.valuationSubring p :=
    F.valuation.valuationSubring.subtype.charP Subtype.val_injective p
  have : CharP F.residueField p :=
    CharP.of_ringHom_of_ne_zero F.residueMap p hp.out.ne_zero
  obtain ⟨n, -, hn⟩ := FiniteField.card F.residueField p
  rw [← Nat.card_eq_fintype_card] at hn
  obtain ⟨π, hπ⟩ := F.exists_uniformizer
  let f := adicLaurentSeriesEvalHom F p hn π hπ
  exact ⟨RingEquiv.ofBijective f
    ⟨f.injective, adicLaurentSeriesEvalHom_surjective F p hn π hπ⟩⟩

/-- In equal positive characteristic the filtered absolute Galois group
determines the isomorphism type of the topological field. This does not
assert that the isomorphism realizes the prescribed map of Galois groups. -/
theorem PreservesUpper.exists_equiv_of_charP (h : PreservesUpper φ)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ τ : L ≃+* K, Continuous τ ∧ Continuous τ.symm ∧
      ∀ x : L, localIntegerValuation K (τ x) = localIntegerValuation L x := by
  have : CharP L p := (ringChar.eq_iff (R := L)).mp
    (h.ringChar_eq.symm.trans (ringChar.eq K p))
  obtain ⟨f⟩ := h.residue_equiv
  obtain ⟨u⟩ := laurent_equiv K p
  obtain ⟨v⟩ := laurent_equiv L p
  obtain ⟨e⟩ := laurent_congr f.symm
  let τ := v.symm.trans (e.trans u)
  exact ⟨τ, continuous_equiv τ, continuous_equiv τ.symm, valuation_equiv τ⟩

end Nyll.NeukirchUchida.Local
