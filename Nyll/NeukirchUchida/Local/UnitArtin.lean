/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Absolute
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Infinite.AbsoluteFiltered

/-! # Local reciprocity recovers the full filtered unit group -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField LocalClassFieldTheory
open ProCGroups.Abelian RamificationTheory.LocalField
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

/-- Restriction of absolute Artin reciprocity to units of the valuation ring. -/
def unitArtin (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : 𝒪[K]ˣ →* localAbsoluteAbelianProfinite K :=
  (separableAbsoluteLocalArtinMap K).toMonoidHom.comp (integerUnitsToFieldUnits K)

/-- Injectivity in the separable-closure realization of the Artin map. -/
theorem artin_injective (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Function.Injective (separableAbsoluteLocalArtinMap K) := by
  intro x y h
  apply absoluteLocalArtinMap_injective K
  exact congrArg (separableToStandardAbsoluteAbelianizationHom K) h

/-- The Artin embedding of local units has trivial kernel. -/
theorem unitArtin_injective (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Function.Injective (unitArtin K) :=
  (artin_injective K).comp (integerUnitsToFieldUnits_injective K)

/-- Compare the absolute abelianizations of the two fields. -/
def abelianEquiv (φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)) :
    localAbsoluteAbelianProfinite K ≃ₜ* localAbsoluteAbelianProfinite L :=
  TopologicalAbelianization.congr φ

/-- Integral depths of the actual absolute filtration compute the image
of unit groups under reciprocity. -/
theorem unitArtin_principal (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) :
    (principalUnits K n).map (unitArtin K) =
      (separableLocalUpperRamificationGroup K n).map
        (localAbsoluteAbelianizationQuotientMap K) := by
  unfold unitArtin
  rw [← Subgroup.map_map]
  exact separableAbsoluteLocalArtinMap_fieldPrincipalUnits_nat K n

/-- The images of all steps of the unit filtration are determined before
any field isomorphism has been constructed. -/
theorem PreservesUpper.map_unitArtin (h : PreservesUpper φ) (n : ℕ) :
    ((principalUnits K n).map (unitArtin K)).map (abelianEquiv φ).toMulEquiv.toMonoidHom =
      (principalUnits L n).map (unitArtin L) := by
  rw [unitArtin_principal K, unitArtin_principal L, ← h.map, Subgroup.map_map, Subgroup.map_map]
  exact congrArg (fun f ↦ (RamificationTheory.LocalField.separableLocalUpperRamificationGroup
    K n).map f) (MonoidHom.ext (fun g ↦ TopologicalAbelianization.congr_apply_mk φ g))

end Nyll.NeukirchUchida.Local
