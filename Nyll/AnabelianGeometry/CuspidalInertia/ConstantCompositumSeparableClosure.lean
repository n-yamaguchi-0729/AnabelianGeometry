/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspConstantFieldCharts
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.SeparableDegree
public import Nyll.AlgebraicCurves.Models.ConstantExtension.BaseGeneration

/-! # Separable closures under extension of constants -/

@[expose] public section

noncomputable section

namespace AnabelianGeometry.CuspidalInertia

universe u

/-- A function field generated over the original field by separable constants
is separable over the original field, including in positive characteristic. -/
theorem separable_of_constantCompositum
    (k κ F L : Type u) [Field k] [Field κ] [Field F] [Field L]
    [Algebra k κ] [Algebra k F] [Algebra k L] [Algebra κ L] [Algebra F L]
    [IsScalarTower k κ L] [IsScalarTower k F L] [Algebra.IsSeparable k κ]
    (hgen : IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤) :
    Algebra.IsSeparable F L := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin κ (Set.range (algebraMap F L)) :=
    hgen.symm ▸ IntermediateField.mem_top
  apply mem_separableClosure_iff.mp
  let S := separableClosure F L
  refine IntermediateField.adjoin_induction κ
    (motive := fun y _ => y ∈ S) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, rfl⟩
    exact S.algebraMap_mem y
  · intro a
    apply mem_separableClosure_iff.mpr
    let i := IsScalarTower.toAlgHom k κ L
    exact IsSeparable.tower_top F
      ((Algebra.IsSeparable.isSeparable k a).map i i.injective)
  · intro x y _ _ hx hy
    exact S.add_mem hx hy
  · intro x _ hx
    exact S.inv_mem hx
  · intro x y _ _ hx hy
    exact S.mul_mem hx hy

/-- The same separably closed field serves both the original function
field and the compositum with separable constants. -/
theorem isSepClosure_of_constantCompositum
    (k κ F L Ω : Type u) [Field k] [Field κ] [Field F] [Field L] [Field Ω]
    [Algebra k κ] [Algebra k F] [Algebra k L] [Algebra κ L] [Algebra F L]
    [IsScalarTower k κ L] [IsScalarTower k F L] [Algebra.IsSeparable k κ]
    [Algebra L Ω] [Algebra F Ω] [IsScalarTower F L Ω] [IsSepClosure L Ω]
    (hgen : IntermediateField.adjoin κ (Set.range (algebraMap F L)) = ⊤) :
    IsSepClosure F Ω := by
  let : Algebra.IsSeparable F L := separable_of_constantCompositum k κ F L hgen
  let : Algebra.IsSeparable L Ω := IsSepClosure.separable
  exact ⟨IsSepClosure.sep_closed L, Algebra.IsSeparable.trans F L Ω⟩

end AnabelianGeometry.CuspidalInertia

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicCurve
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.SmoothProperCurve
open AnabelianGeometry.CuspidalInertia

namespace AlgebraicCurve.CurveModel

universe u

/-- The geometric generic point can use the same separable closure as
the original curve, with the literal constant-base-change field map. -/
theorem isSepClosure_constantBaseEmbedding
    {k κ L : Type u} [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra κ L]
    [Algebra.IsSeparable k κ]
    {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (.of k)) (M : CurveModel κ L)
    (e : M.C ≅ pullback c (specMap k κ))
    (he : e.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (Ω : Type u) [Field Ω] [Algebra L Ω] [IsSepClosure L Ω] :
    let F := C.functionField
    let : Algebra F L := (M.constantBaseEmbedding c e).toAlgebra
    let : Algebra F Ω := ((algebraMap L Ω).comp (algebraMap F L)).toAlgebra
    IsSepClosure F Ω := by
  intro F aFL aFΩ
  let : Algebra k F := (baseToFunctionField c).toAlgebra
  let : Algebra k L := ((algebraMap κ L).comp (algebraMap k κ)).toAlgebra
  have : IsScalarTower k κ L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k F L :=
    IsScalarTower.of_algebraMap_eq fun a => (M.constantBaseEmbedding_constants c e he a).symm
  have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq' rfl
  exact isSepClosure_of_constantCompositum k κ F L Ω (M.adjoin_constantBaseEmbedding_eq_top c e he)

end AlgebraicCurve.CurveModel
