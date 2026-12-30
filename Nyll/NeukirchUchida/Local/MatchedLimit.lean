/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Local.AdditiveLimit
public import Nyll.NeukirchUchida.Local.AdditiveMatch

/-! # Compactness at a fixed matched pair -/

public section

namespace Nyll.NeukirchUchida.Local

open LocalFieldTheory GaloisLevel IntermediateField

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsGalois K A] [IsGalois L B]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {φ : Gal(A/K) ≃ₜ* Gal(B/L)}
    {D : FiniteGaloisIntermediateField K A} {C : FiniteGaloisIntermediateField L B}
    {E : FiniteGaloisIntermediateField K A} {F : FiniteGaloisIntermediateField L B}
    {m : Matches φ D C} {n : Matches φ E F}

open Filter
open scoped Topology

/-- Additive data on a fixed pair are compact for pointwise convergence,
also after including the target in the ambient field. -/
theorem AdditiveAt.limit {ι : Type*} (u : Ultrafilter ι) (a : ι → AdditiveAt m) :
    let _ := ambientNorm K A
    ∃ e : AdditiveAt m, ∀ x : C,
      Tendsto (fun i ↦ ((a i).iso x : A)) (u : Filter ι) (𝓝 (e.iso x : A)) := by
  let := finiteExtensionSpectralNormedField K D
  let := finiteExtensionSpectralValuativeRel K D
  have := finiteExtensionSpectralIsNonarchimedeanLocalField K D
  let := finiteExtensionSpectralNormedField L C
  let := finiteExtensionSpectralValuativeRel L C
  have := finiteExtensionSpectralIsNonarchimedeanLocalField L C
  let _ : TopologicalSpace D := inferInstance
  intro nA
  obtain ⟨e, hv, he⟩ := exists_additive_limit u (fun i ↦ (a i).iso) (fun i ↦ (a i).value)
  have hone : e 1 = 1 := tendsto_nhds_unique_of_eventuallyEq
    (he 1) tendsto_const_nhds (Eventually.of_forall fun i ↦ (a i).one)
  have ha (g : Gal(D/K)) (x : C) : e (m.equiv g x) = g (e x) := by
    apply tendsto_nhds_unique_of_eventuallyEq (he _)
      (((continuous_equiv g.toRingEquiv).tendsto _).comp (he x))
    exact Eventually.of_forall fun i ↦ (a i).action g x
  exact ⟨⟨e, hone, hv, ha⟩, fun x ↦
    ((continuous_spectral D.toIntermediateField.val).tendsto _).comp (he x)⟩

end Nyll.NeukirchUchida.Local
