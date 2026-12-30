/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic

/-!
# Proj Space topological Krull Dim le of is Closed Immersion
-/

@[expose] public section

section ProofImplementation


namespace AlgebraicCurves.Geometry.Projective.Proofs
namespace ProjSpace_topologicalKrullDim_le_of_isClosedImmersion

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DIMPROJSOL

open TopologicalSpace Order

theorem topologicalKrullDim_le_of_iSup_eq_top {X : Type u} [TopologicalSpace X] {ι : Type*}
    (U : ι → Opens X) (hU : iSup U = ⊤) (N : WithBot ℕ∞)
    (hN : ∀ i, topologicalKrullDim (U i) ≤ N) : topologicalKrullDim X ≤ N := by
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
  refine iSup_le fun x => ?_
  have hx : x ∈ iSup U := by
    rw [hU]
    exact Opens.mem_top x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact (iInf_le_of_le (U i : Set X)
    (iInf_le_of_le (U i).isOpen (iInf_le _ hi))).trans (hN i)

end DIMPROJSOL

theorem _root_.AlgebraicGeometry.ProjSpace.topologicalKrullDim_le_of_isClosedImmersion
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι] :
    topologicalKrullDim Z ≤ n := by
  let e := ι.isClosedEmbedding.isEmbedding.toHomeomorph
  rw [e.isHomeomorph.topologicalKrullDim_eq]
  refine (topologicalKrullDim_subspace_le _ _).trans ?_
  simpa using (Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (Nat.zero_lt_succ n)).le

end AlgebraicCurves.Geometry.Projective.Proofs.ProjSpace_topologicalKrullDim_le_of_isClosedImmersion
end ProofImplementation
