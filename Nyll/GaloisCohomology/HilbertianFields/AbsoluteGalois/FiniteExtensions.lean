/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.SmallSubgroups
public import Mathlib.FieldTheory.Galois.Infinite
import StacksFrontier.FieldTheory.Galois.SeparableClosureGaloisGroup

/-!
# Counting extensions inside a Galois extension with small Galois group

A small Galois group bounds the intermediate fields of each positive
degree. The same finiteness holds over a fixed finite intermediate
field by multiplicativity of degrees.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField ProCGroups.FiniteGeneration

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- Inside a Galois extension with small Galois group, only finitely many
intermediate fields have any prescribed positive degree. -/
theorem finite_intermediateFields_of_small (h : HasFiniteOpenSubgroupsOfIndex Gal(Ω/K))
    {n : ℕ} (hn : 0 < n) :
    Set.Finite {F : IntermediateField K Ω | Module.finrank K F = n} := by
  have hinj : Function.Injective (fixingSubgroup (F := K) (E := Ω)) :=
    Function.LeftInverse.injective (g := fixedField)
      (fun E ↦ InfiniteGalois.fixedField_fixingSubgroup E)
  apply Set.Finite.of_injOn _ hinj.injOn (h n)
  intro F hF
  have hd : Module.finrank K F = n := hF
  have : FiniteDimensional K F := FiniteDimensional.of_finrank_pos (hn.trans_eq hd.symm)
  have he : Nat.card (Gal(Ω/K) ⧸ F.fixingSubgroup) = n :=
    (finrank_eq_fixingSubgroup_index Ω F).symm.trans hd
  exact ⟨F.fixingSubgroup_isOpen, (Nat.card_pos_iff.mp (hn.trans_eq he.symm)).2, he⟩

/-- The bound on the number of intermediate fields persists over a
finite subextension, with no normality assumption on that subextension. -/
theorem finite_intermediateFields_over_finite
    (h : HasFiniteOpenSubgroupsOfIndex Gal(Ω/K))
    (E : IntermediateField K Ω) [FiniteDimensional K E] {n : ℕ} (hn : 0 < n) :
    Set.Finite {F : IntermediateField E Ω | Module.finrank E F = n} := by
  have hd := finite_intermediateFields_of_small h (Nat.mul_pos (Module.finrank_pos (R := K)
    (M := E)) hn)
  apply Set.Finite.of_injOn _ (restrictScalars_injective K).injOn hd
  intro F hF
  change Module.finrank K F = Module.finrank K E * n
  rw [← Module.finrank_mul_finrank K E F, (show Module.finrank E F = n from hF)]

/-- Smallness is equivalent to finiteness of the number of intermediate
fields of every given positive degree. -/
theorem small_iff_finite_intermediateFields :
    HasFiniteOpenSubgroupsOfIndex Gal(Ω/K) ↔
      ∀ n : ℕ, 0 < n → Set.Finite {F : IntermediateField K Ω | Module.finrank K F = n} := by
  refine ⟨fun h _ hn ↦ finite_intermediateFields_of_small h hn, ?_⟩
  intro h n
  by_cases hn : 0 < n
  · apply ((h n hn).image fixingSubgroup).subset
    intro H hH
    have he : (fixedField H).fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH.1⟩
    refine ⟨fixedField H, ?_, he⟩
    change Module.finrank K (fixedField H) = n
    rw [finrank_eq_fixingSubgroup_index Ω, he]
    exact hH.2.2
  · apply Set.finite_empty.subset
    intro H hH
    have : Finite (Gal(Ω/K) ⧸ H) := hH.2.1
    exact hn (Nat.card_pos.trans_eq hH.2.2)

/-- A finite intermediate extension of a field with small Galois
group has small relative Galois group in the same ambient extension. -/
theorem small_over_finite (h : HasFiniteOpenSubgroupsOfIndex Gal(Ω/K))
    (E : IntermediateField K Ω) [FiniteDimensional K E] :
    HasFiniteOpenSubgroupsOfIndex Gal(Ω/E) :=
  small_iff_finite_intermediateFields.mpr fun _ hn ↦ finite_intermediateFields_over_finite h E hn

/-- Passing to the topological closure preserves fixed fields. -/
theorem fixedField_topologicalClosure (H : Subgroup Gal(Ω/K)) :
    fixedField H.topologicalClosure = fixedField H := by
  refine le_antisymm (fixedField_le H.le_topologicalClosure) ?_
  exact (le_fixedField_iff_le_fixingSubgroup _ _).mpr (H.topologicalClosure_minimal
    ((le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl)
    (InfiniteGalois.fixingSubgroup_isClosed _))

/-- The Galois group over the fixed field of a small subgroup is small,
even when the subgroup is not closed. -/
theorem small_over_fixedField {H : Subgroup Gal(Ω/K)}
    (hs : HasFiniteOpenSubgroupsOfIndex H) :
    HasFiniteOpenSubgroupsOfIndex Gal(Ω/fixedField H) := by
  rw [← fixedField_topologicalClosure H]
  let e := (InfiniteGalois.fixedFieldGalContinuousMulEquiv
    ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩).symm
  exact small_of_denseRange e.toContinuousMonoidHom e.surjective.denseRange
    (small_topologicalClosure hs)

end HilbertianFields
