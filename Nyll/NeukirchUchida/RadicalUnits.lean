/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Radical
public import Nyll.NeukirchUchida.Specialization
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# Recovering a matching field isomorphism at one finite level

The residue maps may vary with the place. A single nontrivial filter on
triples of two valuation rings and a residue map makes the tests simultaneous.
-/

@[expose] public section

namespace Nyll.NeukirchUchida

open Filter IntermediateField IsLocalRing

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] (φ : Gal(A/K) ≃ₜ* Gal(B/L)) (H : OpenSubgroup Gal(A/K))

local notation "D" => imageFixedField φ H
local notation "F" => fixedField H.toSubgroup

/-- A multiplicative homomorphism matching radicals, with compatible reductions
eventually at a common family of places. -/
def UnitData : Prop :=
  ∃ σ : Dˣ →* Fˣ, (∀ u : Dˣ, RadicalMatch φ H (u : D) (σ u : F)) ∧
    ∃ 𝓕 : Filter (Σ V : ValuationSubring D, Σ W : ValuationSubring F,
      ResidueField V →+* ResidueField W), 𝓕.NeBot ∧
      (∀ y : F, ∀ᶠ p in 𝓕, y ∈ p.2.1) ∧
      ∀ u : Dˣ, ∀ᶠ p in 𝓕, ∃ (a : p.1) (b : p.2.1),
        (a : D) = u ∧ (b : F) = σ u ∧ p.2.2 (residue _ a) = residue _ b

/-- Recover a field embedding without assuming the unit map is bijective. -/
theorem embedding_of_unitData [CharZero K] [CharZero L] [IsAlgClosure K A] [IsAlgClosure L B]
    (h : UnitData φ H) :
    ∃ e : D →+* F, ∀ x : D, RadicalMatch φ H x (e x) := by
  obtain ⟨σ, hσ, 𝓕, h𝓕, hint, hr⟩ := h
  obtain ⟨e, he, -⟩ := existsUnique_ringHom_of_residues σ 𝓕
    (fun p ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) hr hint
  refine ⟨e, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst x
    rw [map_zero]
    intro n hn _ _
    have : NeZero n := ⟨hn⟩
    have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    have : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    have : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
    have : CharZero B := charZero_of_injective_algebraMap (algebraMap L B).injective
    obtain ⟨r, hr⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot B n
    obtain ⟨s, hs⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A n
    exact ⟨0, r, s, zero_pow hn, hr, hs, fun g _ i _ ↦ by rw [map_zero, mul_zero]⟩
  simpa only [← he, Units.val_mk0] using hσ (Units.mk0 x hx)

/-- A genuine field isomorphism furnishes the data at the trivial valuations. -/
theorem unitData_of_equiv (e : D ≃+* F) (he : ∀ x : D, RadicalMatch φ H x (e x)) :
    UnitData φ H := by
  let t : (⊤ : ValuationSubring D) ≃+* (⊤ : ValuationSubring F) :=
    Subring.topEquiv.trans (e.trans Subring.topEquiv.symm)
  refine ⟨(Units.mapEquiv e.toMulEquiv).toMonoidHom, fun u ↦ he u,
    pure ⟨⊤, ⊤, (ResidueField.mapEquiv t).toRingHom⟩, inferInstance,
    fun _ ↦ eventually_pure.mpr (ValuationSubring.mem_top _), fun u ↦ ?_⟩
  exact eventually_pure.mpr ⟨⟨u, ValuationSubring.mem_top _⟩,
    ⟨e u, ValuationSubring.mem_top _⟩, rfl, rfl, rfl⟩

end Nyll.NeukirchUchida
