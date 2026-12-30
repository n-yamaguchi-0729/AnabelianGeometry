/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Isom
public import Nyll.NeukirchUchida.Local.Gluing

/-! # A finite Galois criterion for local reconstruction -/

public section

namespace Nyll.NeukirchUchida.Local

open RamificationTheory.LocalField GaloisLevel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

/-- For a specified isomorphism, unique pointed realization is equivalent
to the finite condition. The isomorphisms at the finite levels can be
chosen independently and need only exist on a cofinal subsystem. -/
theorem realization_iff_finite :
    (∃! e : T ≃+* S, (∃ τ : L ≃+* K, ∀ x : L, e (algebraMap L T x) =
      algebraMap K S (τ x)) ∧ ∀ (g : Gal(S/K)) (x : T), φ g x = e.symm (g (e x))) ↔
      CofinalRealization φ := by
  constructor
  · rintro ⟨e, ⟨-, he⟩, -⟩
    exact cofinal_of_realization e he
  intro h
  obtain ⟨e, he⟩ := realization_of_cofinal φ h
  exact ⟨e, ⟨(existsUnique_baseEquiv φ e he).exists, he⟩, fun _ hf ↦ realization_unique φ hf.2 he⟩

/-- The finite data are sufficient to force preservation of the absolute
upper groups, with no separate filtration hypothesis. -/
theorem preservesUpper_of_cofinal (h : CofinalRealization φ) : PreservesUpper φ := by
  obtain ⟨e, he⟩ := realization_of_cofinal φ h
  exact preservesUpper_of_realization e he

/-- An intrinsic finite-level test for the image of the filtered outer map. -/
theorem mem_range_outerMap_iff_finite (hφ : PreservesUpper φ) :
    (⟨Quotient.mk _ φ, hφ⟩ : FilteredOuter K L) ∈ Set.range outerMap ↔
      CofinalRealization φ := by
  rw [mem_range_outerMap_iff, ← realization_iff_cofinal]
  constructor
  · rintro ⟨e, H, he⟩
    exact ⟨e, realization_of_open φ e H he⟩
  rintro ⟨e, he⟩
  exact ⟨e, ⊤, fun g _ ↦ he g⟩

/-- The pointed theorem can equivalently be formulated at finite levels. -/
theorem filteredPointed_iff_finite :
    FilteredPointed K L ↔ ∀ ψ : Gal(S/K) ≃ₜ* Gal(T/L), PreservesUpper ψ →
      CofinalRealization ψ :=
  ⟨fun h ψ hψ ↦ realization_iff_finite.mp (h ψ hψ),
    fun h ψ hψ ↦ realization_iff_finite.mpr (h ψ hψ)⟩

end Nyll.NeukirchUchida.Local
