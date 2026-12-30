/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.Compact
public import Nyll.NeukirchUchida.Gluing
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Simultaneous limits on finite local extensions -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory IntermediateField Filter
open scoped Topology

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

/-- The spectral topology on the ambient algebraic extension supplies a
single Hausdorff space in which to compare the finite-level limits. -/
abbrev ambientNorm (K A : Type*) [Field K] [Field A] [Algebra K A] [Algebra.IsAlgebraic K A]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    NontriviallyNormedField A := by
  letI := localFieldNontriviallyNormedField K
  letI := localFieldIsUltrametricDist K
  exact spectralNorm.nontriviallyNormedField K A

/-- Each embedding of a finite level in the ambient field is continuous. -/
theorem continuous_spectral {E : Type*} [Field E] [Algebra K E]
    [FiniteDimensional K E] (i : E →ₐ[K] A) :
    let _ := finiteExtensionSpectralNormedField K E
    let _ := ambientNorm K A
    Continuous i := by
  let := localFieldNontriviallyNormedField K
  have := localFieldIsUltrametricDist K
  let := spectralNorm.nontriviallyNormedField K A
  let := spectralNorm.nontriviallyNormedField K E
  let _ : NormedSpace K A := spectralNorm.normedSpace K A
  let _ : NormedSpace K E := spectralNorm.normedSpace K E
  exact i.toLinearMap.continuous_of_finiteDimensional

/-- Compactness can be used independently at each finite level. In the
ambient field the resulting limit also commutes with every fixed translate. -/
theorem exists_level_limit {ι : Type*} (u : Ultrafilter ι) (H : OpenSubgroup Gal(A/K))
    (f : ι → imageFixedField φ H ≃+* fixedField H.toSubgroup) :
    let _ := ambientNorm K A
    ∃ e : imageFixedField φ H ≃+* fixedField H.toSubgroup,
      ∀ (g : Gal(A/K)) (x : imageFixedField φ H),
        Tendsto (fun i ↦ g (f i x)) (u : Filter ι) (𝓝 (g (e x))) := by
  let E := fixedField H.toSubgroup
  let F := imageFixedField φ H
  obtain ⟨hE, hF⟩ := finiteDimensional_fixedFields φ H.toSubgroup H.isOpen
  let := finiteExtensionSpectralNormedField K E
  let := finiteExtensionSpectralValuativeRel K E
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let := finiteExtensionSpectralNormedField L F
  let := finiteExtensionSpectralValuativeRel L F
  have := finiteExtensionSpectralIsNonarchimedeanLocalField L F
  obtain ⟨e, he⟩ := exists_limit (K := E) (L := F) u f
  let _ : TopologicalSpace E := inferInstance
  let := ambientNorm K A
  refine ⟨e, fun g x ↦ ?_⟩
  let i : E →ₐ[K] A := g.toAlgHom.comp E.val
  exact ((continuous_spectral i).tendsto _).comp (he x)

end Nyll.NeukirchUchida.Local
