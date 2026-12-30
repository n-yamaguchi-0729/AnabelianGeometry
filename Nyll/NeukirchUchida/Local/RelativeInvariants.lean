/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Absolute
public import Nyll.ValuedFieldTheory.Ramification.LocalField.FirstRamificationComparison
public import Nyll.ValuedFieldTheory.Ramification.LocalField.InertiaCard

/-! # Relative ramification indices and residue degrees of matched extensions -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField.AntitoneNormalSubgroupFiltration
open GaloisLevel RamificationTheory.HilbertRamification
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

local notation "S" => SeparableClosure K
local notation "T" => SeparableClosure L

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}
    {E : FiniteGaloisIntermediateField K (SeparableClosure K)}
    {F : FiniteGaloisIntermediateField L (SeparableClosure L)}

private theorem index_eq_card (K M : Type*) [Field K] [Field M]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M] :
    ramificationIndex (localCompleteDVF K).toDVF (chosenLocalExtensionCompleteDVF K M).toDVF =
      Nat.card (localLowerRamificationGroup K M 0) := by
  let u := localCompleteDVF K
  let v := chosenLocalExtensionCompleteDVF K M
  have : u.valuation.HasExtension v.valuation := chosenLocalExtensionCompleteDVF_hasExtension K M
  have he : localLowerRamificationGroup K M 0 = CompleteDVF.inertiaGroup u v := by
    ext g
    exact mem_lowerRamificationGroup_zero_iff_completeDVF_inertiaGroup u v
      (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K M) g
  rw [he, ← chosenLocalExtension_inertia_card_eq_ramificationIndex K M]
  have hs := CompleteDVF.inertiaGroup_map_galEquivDecompositionGroup u v
  let e := (CompleteDVF.galEquivDecompositionGroup u v).subgroupMap
    (CompleteDVF.inertiaGroup u v)
  exact (Nat.card_congr (e.trans (MulEquiv.subgroupCongr hs)).toEquiv).symm

private theorem index_degree (K M : Type*) [Field K] [Field M]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K M] [FiniteDimensional K M] [IsGalois K M] :
    Nat.card (localLowerRamificationGroup K M 0) *
        residueDegree (localCompleteDVF K).toDVF (chosenLocalExtensionCompleteDVF K M).toDVF =
      Nat.card Gal(M/K) := by
  rw [← index_eq_card, IsGalois.card_aut_eq_finrank]
  let u := localCompleteDVF K
  let v := chosenLocalExtensionCompleteDVF K M
  have : u.valuation.HasExtension v.valuation := chosenLocalExtensionCompleteDVF_hasExtension K M
  have : IsScalarTower u.valuationSubring v.valuationSubring M :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact ramificationIndex_mul_residueDegree_eq_degree_of_finite_separable u v

/-- A finite criterion using the lower filtration even though lower
numbering does not commute with passage to quotients. -/
theorem preservesUpper_iff_lower :
    PreservesUpper φ ↔ ∀ {E : FiniteGaloisIntermediateField K S}
      {F : FiniteGaloisIntermediateField L T} (m : Matches φ E F) (s : ℝ),
        (localLowerRamificationGroup K E s).map m.equiv.toMonoidHom =
          localLowerRamificationGroup L F s := by
  rw [preservesUpper_iff_finite]
  exact ⟨fun h _ _ m ↦ lower_of_upper (h m), fun h _ _ m ↦ upper_iff_lower.mpr (h m)⟩

private theorem inertia_card (h : PreservesUpper φ) (m : Matches φ E F) :
    Nat.card (localLowerRamificationGroup K E 0) =
      Nat.card (localLowerRamificationGroup L F 0) :=
  Nat.card_congr ((m.equiv.subgroupMap _).trans
    (MulEquiv.subgroupCongr (preservesUpper_iff_lower.mp h m 0))).toEquiv

/-- Recovery of the ramification index of each finite Galois level. -/
theorem PreservesUpper.ramificationIndex_eq (h : PreservesUpper φ) (m : Matches φ E F) :
    ramificationIndex (localCompleteDVF K).toDVF (chosenLocalExtensionCompleteDVF K E).toDVF =
      ramificationIndex (localCompleteDVF L).toDVF (chosenLocalExtensionCompleteDVF L F).toDVF := by
  rw [index_eq_card, index_eq_card, inertia_card h m]

/-- Recovery of the relative residue degree of each finite Galois level. -/
theorem PreservesUpper.residueDegree_eq (h : PreservesUpper φ) (m : Matches φ E F) :
    residueDegree (localCompleteDVF K).toDVF (chosenLocalExtensionCompleteDVF K E).toDVF =
      residueDegree (localCompleteDVF L).toDVF (chosenLocalExtensionCompleteDVF L F).toDVF := by
  apply Nat.eq_of_mul_eq_mul_left
    (show 0 < Nat.card (localLowerRamificationGroup K E 0) from Nat.card_pos)
  rw [index_degree, inertia_card h m, index_degree]
  exact Nat.card_congr m.equiv.toEquiv

end Nyll.NeukirchUchida.Local
