/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # Finite models for finite levels over a perfection -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField

/-- A finite level over a purely inseparable extension is purely inseparable
over a finite extension of the original field. The model can contain any
prescribed finite set of elements. -/
theorem exists_finite_pure_level (K P : Type*) {F : Type*} [Field K] [Field P] [Field F]
    [Algebra K P] [Algebra K F] [Algebra P F] [IsScalarTower K P F]
    [IsPurelyInseparable K P] [FiniteDimensional P F] {s : Set F} (hs : s.Finite) :
    ∃ E : IntermediateField K F, FiniteDimensional K E ∧ IsPurelyInseparable E F ∧
      s ⊆ (E : Set F) := by
  let b := Module.finBasis P F
  let t := s ∪ Set.range b
  let E := adjoin K t
  have : Finite t := hs.union (Set.finite_range _)
  have := IsPurelyInseparable.isAlgebraic K P
  have := Algebra.IsAlgebraic.trans K P F
  refine ⟨E, inferInstance, ?_, fun _ hx ↦ subset_adjoin K t (Or.inl hx)⟩
  have hP (a : P) : algebraMap P F a ∈ perfectClosure E F := by
    obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem K (ringExpChar K) a
    refine (mem_perfectClosure_iff_pow_mem (ringExpChar K)).mpr
      ⟨n, algebraMap K E c, ?_⟩
    rw [← IsScalarTower.algebraMap_apply K E F, IsScalarTower.algebraMap_apply K P F, hc,
      map_pow]
  apply isPurelyInseparable_iff_perfectClosure_eq_top.mpr
  apply top_unique
  intro x _
  rw [← b.sum_repr x]
  apply sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact mul_mem (hP _) ((perfectClosure E F).algebraMap_mem
    ⟨b i, subset_adjoin K t (Or.inr (Set.mem_range_self i))⟩)

end Nyll.NeukirchUchida.Positive
