/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.UnitArtin
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormContinuity
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ProfiniteUnits

/-! # The filtered unit isomorphism induced by reciprocity -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField LocalClassFieldTheory
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

variable {φ : Gal(SeparableClosure K/K) ≃ₜ* Gal(SeparableClosure L/L)}

/-- Reciprocity identifies the units with the image of inertia. -/
theorem PreservesUpper.map_unitArtin_range (h : PreservesUpper φ) :
    (unitArtin K).range.map (abelianEquiv φ).toMulEquiv.toMonoidHom = (unitArtin L).range := by
  have h₀ := h.map_unitArtin 0
  rwa [principalUnits_zero, principalUnits_zero, ← MonoidHom.range_eq_map,
    ← MonoidHom.range_eq_map (unitArtin L)] at h₀

/-- The isomorphism on units directly induced by the given filtered group
isomorphism, in the same direction as the map of Galois groups. -/
def PreservesUpper.unitEquiv (h : PreservesUpper φ) : 𝒪[K]ˣ ≃* 𝒪[L]ˣ :=
  (MonoidHom.ofInjective (unitArtin_injective K)).trans
    (((abelianEquiv φ).toMulEquiv.subgroupMap (unitArtin K).range).trans
      ((MulEquiv.subgroupCongr h.map_unitArtin_range).trans
        (MonoidHom.ofInjective (unitArtin_injective L)).symm))

/-- Evaluation of the induced map on local units via the two Artin maps. -/
theorem PreservesUpper.unitEquiv_artin (h : PreservesUpper φ) (x : 𝒪[K]ˣ) :
    unitArtin L (h.unitEquiv x) = abelianEquiv φ (unitArtin K x) := by
  let y := MulEquiv.subgroupCongr h.map_unitArtin_range
    ((abelianEquiv φ).toMulEquiv.subgroupMap (unitArtin K).range
      (MonoidHom.ofInjective (unitArtin_injective K) x))
  exact congrArg (fun z : (unitArtin L).range ↦ z.val)
    ((MonoidHom.ofInjective (unitArtin_injective L)).apply_symm_apply y)

/-- The induced unit isomorphism matches the full principal-unit filtration. -/
theorem PreservesUpper.unitEquiv_principal (h : PreservesUpper φ) (n : ℕ) (x : 𝒪[K]ˣ) :
    x ∈ principalUnits K n ↔ h.unitEquiv x ∈ principalUnits L n := by
  constructor
  · intro hx
    have hi : unitArtin L (h.unitEquiv x) ∈ (principalUnits L n).map (unitArtin L) := by
      rw [← h.map_unitArtin, h.unitEquiv_artin]
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, hy, he⟩ := hi
    exact unitArtin_injective L he ▸ hy
  intro hx
  have hi := Subgroup.mem_map_of_mem (unitArtin L) hx
  rw [← h.map_unitArtin, h.unitEquiv_artin] at hi
  obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := hi
  exact unitArtin_injective K ((abelianEquiv φ).injective he) ▸ hy

private theorem artin_embedding (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Topology.IsEmbedding (unitArtin K) := by
  have : CompactSpace 𝒪[K]ˣ := inferInstanceAs (CompactSpace (localUnits_profinite K))
  have h : Continuous (unitArtin K) :=
    (separableAbsoluteLocalArtinMap K).continuous.comp (integerUnitsToFieldUnits_continuous K)
  exact h.isClosedEmbedding (unitArtin_injective K) |>.isEmbedding

/-- The unit isomorphism is continuous for the native topologies. -/
theorem PreservesUpper.continuous_unitEquiv (h : PreservesUpper φ) : Continuous h.unitEquiv := by
  apply (artin_embedding L).continuous_iff.mpr
  have he : unitArtin L ∘ h.unitEquiv = abelianEquiv φ ∘ unitArtin K :=
    funext h.unitEquiv_artin
  rw [he]
  exact (abelianEquiv φ).continuous.comp (artin_embedding K).continuous

end Nyll.NeukirchUchida.Local
