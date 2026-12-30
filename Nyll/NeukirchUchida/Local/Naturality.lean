/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitEquiv
public import Nyll.NeukirchUchida.Conjugation
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Infinite.AbsoluteArtinEquiv

/-! # Compatibility of recovered local units with field isomorphisms -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField LocalClassFieldTheory
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

/-- The valuation compatibility used in Artin naturality is automatic
for an abstract isomorphism of local fields. -/
theorem valuation_compatible (a : K ≃+* L) : SemilinearValuationCompatible K L a := by
  let : Algebra K L := a.toRingHom.toAlgebra
  refine ⟨Valuation.isEquiv_iff_val_le_one.mpr ?_⟩
  intro x
  change ValuativeRel.valuation K x ≤ 1 ↔ ValuativeRel.valuation L (a x) ≤ 1
  have hK := map_le_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
    (a := ValuativeRel.valuation K x) (b := 1)
  have hL := map_le_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt L)
    (a := ValuativeRel.valuation L (a x)) (b := 1)
  rw [← hK, ← hL, map_one, map_one]
  change localIntegerValuation K x ≤ 1 ↔ localIntegerValuation L (a x) ≤ 1
  rw [valuation_equiv]

/-- Whenever a field isomorphism induces the prescribed map of Galois groups,
its effect on units is forced by the filtered reciprocity construction. -/
theorem PreservesUpper.unitEquiv_eq (h : PreservesUpper φ)
    (τ : L ≃+* K) (e : SeparableClosure L ≃+* SeparableClosure K)
    (he : ∀ x : L, e (algebraMap L (SeparableClosure L) x) =
      algebraMap K (SeparableClosure K) (τ x))
    (hφ : ∀ (g : Gal(SeparableClosure K/K)) (x : SeparableClosure L),
      φ g x = e.symm (g (e x))) (x : 𝒪[K]ˣ) :
    ((h.unitEquiv x : 𝒪[L]) : L) = τ.symm ((x : 𝒪[K]) : K) := by
  have hc := symm_over τ e he
  have hm : φ = ClassFieldTheory.semilinearGaloisContinuousEquiv τ.symm e.symm hc := by
    apply ContinuousMulEquiv.ext
    exact fun g ↦ AlgEquiv.ext (hφ g)
  have ha := h.unitEquiv_artin x
  have hb := separableAbsoluteLocalArtinMap_equiv K L τ.symm e.symm hc
    (valuation_compatible τ.symm) (integerUnitsToFieldUnits K x)
  rw [← hm] at hb
  exact congrArg Units.val (artin_injective L (ha.trans hb))

end Nyll.NeukirchUchida.Local
