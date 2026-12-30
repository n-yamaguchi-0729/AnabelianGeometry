/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.CuspidalInertia.ClosedCuspConstantFieldCharts

/-! # One ambient algebraic closure for both actual cusp charts -/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve CategoryTheory CategoryTheory.Limits
open AlgebraicCurve AnabelianGeometry.CuspidalInertia

namespace AlgebraicCurve.CurveModel

universe u

/-- The geometric function-field closure is also an algebraic closure of the
original curve's function field, under its specified inclusion into the
geometric constant compositum. -/
theorem isAlgClosure_constantBaseEmbedding
    {k κ L : Type u} [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra κ L]
    [Algebra.IsAlgebraic k κ]
    {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (.of k)) (M : CurveModel κ L)
    (e : M.C ≅ pullback c (specMap k κ))
    (he : e.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (Ω : Type u) [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] :
    let F := C.functionField
    let : Algebra F L := (M.constantBaseEmbedding c e).toAlgebra
    let : Algebra F Ω := ((algebraMap L Ω).comp (algebraMap F L)).toAlgebra
    IsAlgClosure F Ω := by
  intro F aFL aFΩ
  let : Algebra k F := (baseToFunctionField c).toAlgebra
  let : Algebra k L := ((algebraMap κ L).comp (algebraMap k κ)).toAlgebra
  have : IsScalarTower k κ L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k F L :=
    IsScalarTower.of_algebraMap_eq fun a => (M.constantBaseEmbedding_constants c e he a).symm
  have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic F L :=
    algebraic_of_constantCompositum k κ F L (M.adjoin_constantBaseEmbedding_eq_top c e he)
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F L Ω
  exact ⟨IsAlgClosure.isAlgClosed L, inferInstance⟩

/-- The original function-field embedding into the common closure is over
the same original constants as the prescribed geometric marking. -/
theorem constantBaseEmbedding_ambient_scalarTower
    {k κ L : Type u} [Field k] [Field κ] [Field L] [Algebra k κ] [Algebra κ L]
    {C : Scheme.{u}} [IsIntegral C] (c : C ⟶ Spec (.of k)) (M : CurveModel κ L)
    (e : M.C ≅ pullback c (specMap k κ))
    (he : e.hom ≫ pullback.snd c (specMap k κ) = M.toBase)
    (Ω : Type u) [Field Ω] [Algebra L Ω] [Algebra k Ω] [Algebra κ Ω]
    [IsScalarTower k κ Ω] [IsScalarTower κ L Ω] :
    let F := C.functionField
    let : Algebra k F := (baseToFunctionField c).toAlgebra
    let : Algebra F L := (M.constantBaseEmbedding c e).toAlgebra
    let : Algebra F Ω := ((algebraMap L Ω).comp (algebraMap F L)).toAlgebra
    IsScalarTower k F Ω := by
  intro F aKF aFL aFΩ
  apply IsScalarTower.of_algebraMap_eq
  intro a
  calc
    algebraMap k Ω a = algebraMap κ Ω (algebraMap k κ a) :=
      IsScalarTower.algebraMap_apply k κ Ω a
    _ = algebraMap L Ω (algebraMap κ L (algebraMap k κ a)) :=
      IsScalarTower.algebraMap_apply κ L Ω _
    _ = algebraMap L Ω (algebraMap F L (algebraMap k F a)) :=
      congrArg (algebraMap L Ω) (M.constantBaseEmbedding_constants c e he a).symm
    _ = algebraMap F Ω (algebraMap k F a) := rfl

end AlgebraicCurve.CurveModel
