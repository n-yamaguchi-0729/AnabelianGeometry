/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
public import Nyll.AlgebraicCurves.Models.FunctionFields.FieldReparametrization

/-! # A smooth proper curve with prescribed function field coordinates -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicCurve.CurveModel

/-- Change the field coordinates of the place model without replacing its scheme.
The given equivalence points from the coordinate field to the geometric field. -/
noncomputable def withFieldIdentification {k : Type u} [Field k] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    {L : Type v} [Field L] [Algebra k L] (e : L ≃+* C.functionField)
    (he : ∀ a : k, e (algebraMap k L a) = baseToFunctionField c a) : CurveModel k L := by
  let : Algebra k C.functionField := (baseToFunctionField c).toAlgebra
  let coord : L ≃ₐ[k] C.functionField := AlgEquiv.ofCommutes (e := e) he
  exact (ofSmoothProperCurve c).reparametrizeField coord.symm

end AlgebraicCurve.CurveModel
