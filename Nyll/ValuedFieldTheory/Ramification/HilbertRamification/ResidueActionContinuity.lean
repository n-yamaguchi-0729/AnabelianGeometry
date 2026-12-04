/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.ResidueExactSequence
public import Mathlib.FieldTheory.KrullTopology

/-! # Continuity of the residue action -/

@[expose] public section

noncomputable section

open IsLocalRing
open scoped Topology

namespace RamificationTheory.HilbertRamification.ValuationSubring

universe u v

/-- The residue action of an original decomposition subgroup is continuous
for the subspace Krull topology and the residue Krull topology. -/
theorem decompositionGroupResidueAction_continuous
    (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (V : _root_.ValuationSubring L) :
    Continuous (decompositionGroupResidueAction K V) := by
  classical
  let k := decompositionResidueField K V
  let R := selectedResidueField V
  let f := decompositionGroupResidueAction K V
  apply continuous_of_tendsto_nhds_one f
  rw [Filter.tendsto_def]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff k R U).mp hU
  let _ : Field k := decompositionResidueField.instField K V
  let _ : Algebra k E := E.algebra
  let _ : Module.Free k E := Module.Free.of_basis (Module.Basis.ofVectorSpace k E)
  let _ : FiniteDimensional k E := hE
  let b : Module.Basis _ k E := Module.finBasis k E
  choose a ha using fun i => residue_surjective (R := V) ((b i : E) : R)
  let S : Set L := Set.range (fun i => (a i : L))
  let _ : Finite S := (Set.finite_range (fun i => (a i : L))).to_subtype
  let B : IntermediateField K L := IntermediateField.adjoin K S
  have hB : FiniteDimensional K B :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hN : (B.fixingSubgroup : Set (L ≃ₐ[K] L)) ∈ 𝓝 1 :=
    (krullTopology_mem_nhds_one_iff K L _).mpr ⟨B, hB, le_rfl⟩
  have hC : Continuous (fun σ : decompositionGroup K V => (σ : L ≃ₐ[K] L)) :=
    continuous_subtype_val
  have hD : {σ : decompositionGroup K V | (σ : L ≃ₐ[K] L) ∈ B.fixingSubgroup} ∈ 𝓝 1 :=
    hC.continuousAt.preimage_mem_nhds hN
  apply Filter.mem_of_superset hD
  intro σ hσ
  apply hEU
  apply (IntermediateField.mem_fixingSubgroup_iff E (f σ)).mpr
  intro z hz
  have hlin : (f σ).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := by
    apply b.ext
    intro i
    change f σ ((b i : E) : R) = ((b i : E) : R)
    rw [← ha i, decompositionGroupResidueAction_residue]
    apply congrArg (residue V)
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff B (σ : L ≃ₐ[K] L)).mp hσ (a i : L)
      (IntermediateField.subset_adjoin K S (Set.mem_range_self i))
  exact LinearMap.congr_fun hlin ⟨z, hz⟩

end RamificationTheory.HilbertRamification.ValuationSubring
