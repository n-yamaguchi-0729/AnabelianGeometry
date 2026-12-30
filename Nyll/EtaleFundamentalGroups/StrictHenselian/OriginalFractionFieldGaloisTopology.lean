/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.OriginalFractionFieldGalois
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The original fraction-field Galois comparison preserves the Krull topology

A finite intermediate field over the displayed fraction field is finite
over the canonical fraction field because their coefficient map is
surjective. The original scalar comparison therefore carries every basic
Krull neighborhood continuously. Compactness gives continuity of its inverse.

-/

@[expose] public section

noncomputable section

open scoped Topology

namespace EtaleFundamentalGroups.StrictHenselian

universe u v w

private theorem extendScalarsHomOfSurjective_continuous
    (F : Type u) (K : Type v) (L : Type w) [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    (h : Function.Surjective (algebraMap F K)) :
    Continuous (AlgEquiv.extendScalarsHomOfSurjective (A := L) h :
      Gal(L/F) ≃* Gal(L/K)) := by
  let e : Gal(L/F) ≃* Gal(L/K) := AlgEquiv.extendScalarsHomOfSurjective h
  have small (E : IntermediateField K L) [FiniteDimensional K E] :
      (e ⁻¹' (E.fixingSubgroup : Set Gal(L/K))) ∈ 𝓝 (1 : Gal(L/F)) := by
    have : FiniteDimensional F K := Module.Finite.of_surjective (Algebra.linearMap F K) h
    refine (krullTopology_mem_nhds_one_iff F L _).mpr
      ⟨E.restrictScalars F, Module.Finite.trans (R := F) K E, ?_⟩
    intro σ fixed
    exact (IntermediateField.mem_fixingSubgroup_iff E (e σ)).mpr
      ((IntermediateField.mem_fixingSubgroup_iff (E.restrictScalars F) σ).mp fixed)
  apply continuous_of_continuousAt_one e.toMonoidHom
  apply continuousAt_def.mpr
  intro U mem
  rw [map_one] at mem
  obtain ⟨E, finite, inside⟩ := (krullTopology_mem_nhds_one_iff K L U).mp mem
  exact Filter.mem_of_superset (small E) (fun _ hσ => inside hσ)

/-- The canonical-to-original fraction-field Galois comparison is continuous
for the original Krull topologies. -/
theorem originalFractionFieldGaloisEquiv_continuous
    (A : Type u) (K : Type v) (L : Type w)
    [CommRing A] [IsDomain A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [FaithfulSMul A L]
    [Algebra K L] [IsScalarTower A K L] :
    let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
    let : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
    Continuous (originalFractionFieldGaloisEquiv A K L) := by
  intro actualFractionAlgebra actualAmbientAlgebra
  have : IsScalarTower (FractionRing A) K L := inferInstance
  exact extendScalarsHomOfSurjective_continuous (FractionRing A) K L
    (fractionFieldBaseMap_surjective A K)

/-- The same literal original automorphism comparison is a homeomorphism
when the ambient field is the original separable closure. -/
theorem originalFractionFieldGaloisEquiv_isHomeomorph
    (A : Type u) (K : Type v) (L : Type w)
    [CommRing A] [IsDomain A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [FaithfulSMul A L]
    [Algebra K L] [IsScalarTower A K L] [IsGalois K L] [IsSepClosed L] :
    let : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
    let : Algebra (FractionRing A) L := FractionRing.liftAlgebra A L
    IsHomeomorph (originalFractionFieldGaloisEquiv A K L) := by
  intro actualFractionAlgebra actualAmbientAlgebra
  have : IsSepClosure (FractionRing A) L := originalFractionField_isSepClosure A K L
  rw [isHomeomorph_iff_continuous_bijective]
  exact ⟨originalFractionFieldGaloisEquiv_continuous A K L,
    (originalFractionFieldGaloisEquiv A K L).bijective⟩

end EtaleFundamentalGroups.StrictHenselian
