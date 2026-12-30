/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.SeparatingTranscendental
import Mathlib.FieldTheory.PrimitiveElement

/-!
# A separating parameter after extension of the constants

Choose one primitive element over the original parameter field. Its image
is separable over the enlarged parameter field and generates the entire
target because the new constants are already in the base.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

open IntermediateField

private theorem finite_separable_of_primitive {A B : Type*} [Field A] [Field B] [Algebra A B]
    {x : B} (sep : IsSeparable A x) (full : A⟮x⟯ = ⊤) :
    FiniteDimensional A B ∧ Algebra.IsSeparable A B := by
  have finite : FiniteDimensional A A⟮x⟯ :=
    IntermediateField.adjoin.finiteDimensional sep.isIntegral
  constructor
  · apply Module.Finite.of_surjective (A⟮x⟯).val.toLinearMap
    intro y
    have hy : y ∈ A⟮x⟯ := by rw [full]; exact IntermediateField.mem_top
    exact ⟨⟨y, hy⟩, rfl⟩
  rw [← separableClosure.eq_top_iff, eq_top_iff, ← full]
  exact adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr sep)

private theorem finite_separable_adjoin_of_tower
    {T F K' F' : Type*} [Field T] [Field F] [Field K'] [Field F']
    [Algebra T F] [FiniteDimensional T F] [Algebra.IsSeparable T F]
    [Algebra K' F'] [Algebra F F'] [Algebra T F'] [IsScalarTower T F F']
    (U : IntermediateField K' F') [Algebra T U] [IsScalarTower T U F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    FiniteDimensional U F' ∧ Algebra.IsSeparable U F' := by
  let i := IsScalarTower.toAlgHom T F F'
  obtain ⟨x, generates⟩ := Field.exists_primitive_element T F
  have sep : IsSeparable U (i x) := IsSeparable.tower_top U
    (IsSeparable.map i i.injective (Algebra.IsSeparable.isSeparable T x))
  let E := IntermediateField.adjoin U {i x}
  have contains : (⊤ : IntermediateField T F) ≤ (E.restrictScalars T).comap i := by
    rw [← generates]
    exact adjoin_simple_le_iff.mpr (mem_adjoin_simple_self U (i x))
  have full : E = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := K'), eq_top_iff, ← hgen]
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨a, rfl⟩
    exact contains (show a ∈ (⊤ : IntermediateField T F) from IntermediateField.mem_top)
  exact finite_separable_of_primitive sep full

/-- The image of a separating parameter still defines a finite separable extension. -/
theorem finite_separable_adjoin_constantBaseChange
    {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F']
    [Algebra K F] [Algebra K' F'] [Algebra K K'] [Algebra F F'] [Algebra K F']
    [IsScalarTower K K' F'] [IsScalarTower K F F']
    (t : F) [FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin K ({t} : Set F)) F]
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤) :
    FiniteDimensional (IntermediateField.adjoin K' ({algebraMap F F' t} : Set F')) F' ∧
      Algebra.IsSeparable (IntermediateField.adjoin K' ({algebraMap F F' t} : Set F')) F' := by
  let T := K⟮t⟯
  let U := K'⟮algebraMap F F' t⟯
  let j := IsScalarTower.toAlgHom K F F'
  have lands : T ≤ (U.restrictScalars K).comap j :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K' (algebraMap F F' t))
  let : Algebra T F' := ((algebraMap F F').comp (algebraMap T F)).toAlgebra
  have towerF :=
    IsScalarTower.of_algebraMap_eq (R := ↥T) (S := F) (A := F') fun _ => rfl
  let : Algebra T U :=
    ((algebraMap T F').codRestrict U.toSubring (fun a => lands a.property)).toAlgebra
  have towerU :=
    IsScalarTower.of_algebraMap_eq (R := ↥T) (S := ↥U) (A := F') fun _ => rfl
  exact finite_separable_adjoin_of_tower (T := T) U hgen

end AlgebraicCurve
