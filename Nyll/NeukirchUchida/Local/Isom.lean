/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.OpenDescent
public import Nyll.NeukirchUchida.Local.Outer

/-! # Pointed and outer formulations over local fields -/

@[expose] public section

namespace Nyll.NeukirchUchida.Local

open RamificationTheory.LocalField GaloisLevel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

/-- Local pointed reconstruction with the absolute upper filtration fixed.
This statement concerns all nonarchimedean local fields, in either
characteristic. -/
def FilteredPointed (K L : Type*) [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] : Prop :=
  ∀ φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L), PreservesUpper φ →
    ∃! e : SeparableClosure L ≃+* SeparableClosure K,
      (∃ τ : L ≃+* K, ∀ x : L, e (algebraMap L (SeparableClosure L) x) =
        algebraMap K (SeparableClosure K) (τ x)) ∧
      ∀ (g : Gal(SeparableClosure K/K)) (x : SeparableClosure L), φ g x = e.symm (g (e x))

/-- Characterize the image using only one open subgroup. -/
theorem mem_range_outerMap_iff (hφ : PreservesUpper φ) :
    (⟨Quotient.mk _ φ, hφ⟩ : FilteredOuter K L) ∈ Set.range outerMap ↔
      ∃ (e : T ≃+* S) (H : OpenSubgroup Gal(S/K)),
        ∀ g ∈ H, ∀ x : T, φ g x = e.symm (g (e x)) := by
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨e, -, he⟩ := (Separable.toOuter_eq_iff τ φ).mp (congrArg Subtype.val hτ)
    exact ⟨e, ⊤, fun g _ ↦ he g⟩
  rintro ⟨e, H, h⟩
  have he := realization_of_open φ e H h
  obtain ⟨τ, hτ, -⟩ := existsUnique_baseEquiv φ e he
  exact ⟨τ, Subtype.ext ((Separable.toOuter_eq_iff τ φ).mpr ⟨e, hτ, he⟩)⟩

/-- Surjectivity onto the filtered outer classes and pointed reconstruction
are equivalent. The unique lift also determines its base isomorphism. -/
theorem filteredPointed_iff_surjective :
    FilteredPointed K L ↔ Function.Surjective (outerMap (K := K) (L := L)) := by
  constructor
  · rintro h ⟨⟨φ⟩, hφ⟩
    obtain ⟨e, ⟨⟨τ, hτ⟩, he⟩, -⟩ := h φ hφ
    exact ⟨τ, Subtype.ext ((Separable.toOuter_eq_iff τ φ).mpr ⟨e, hτ, he⟩)⟩
  intro h φ hφ
  obtain ⟨τ, hτ⟩ := h ⟨Quotient.mk _ φ, hφ⟩
  obtain ⟨e, he, hφe⟩ := (Separable.toOuter_eq_iff τ φ).mp (congrArg Subtype.val hτ)
  exact ⟨e, ⟨⟨τ, he⟩, hφe⟩, fun _ hf ↦ realization_unique φ hf.2 hφe⟩

end Nyll.NeukirchUchida.Local
