/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.OpenConstantField

/-! # Cofinality of finite Galois constant extensions -/

public section

namespace KummerTheory

variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ] [IsGalois k κ]

/-- The actual finite constant fields containing a prescribed finite field
are cofinal among the open arithmetic subgroups of the same closure. -/
theorem exists_finiteGaloisIntermediateField_ge_fixing_le_of_open
    [Finite k] (D : IntermediateField k κ) [FiniteDimensional k D]
    (G : OpenSubgroup Gal(κ/k)) :
    ∃ E : FiniteGaloisIntermediateField k κ,
      D ≤ E.toIntermediateField ∧ E.fixingSubgroup ≤ G.toSubgroup := by
  obtain ⟨F, hfin, hfix, -, -⟩ :=
    exists_finiteIntermediateField_openSubgroup_equiv_apply G
  have : FiniteDimensional k F := hfin
  have : Finite D := Module.finite_of_finite k
  have : Finite F := Module.finite_of_finite k
  let D' : FiniteGaloisIntermediateField k κ := .mk D
  let F' : FiniteGaloisIntermediateField k κ := .mk F
  let E := D' ⊔ F'
  have hDE : D ≤ E.toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff D' E).mp le_sup_left
  have hFE : F ≤ E.toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff F' E).mp le_sup_right
  refine ⟨E, hDE, ?_⟩
  rw [← hfix]
  intro σ hσ
  apply (IntermediateField.mem_fixingSubgroup_iff F σ).mpr
  intro x hx
  exact (IntermediateField.mem_fixingSubgroup_iff E.toIntermediateField σ).mp hσ x (hFE hx)

end KummerTheory
