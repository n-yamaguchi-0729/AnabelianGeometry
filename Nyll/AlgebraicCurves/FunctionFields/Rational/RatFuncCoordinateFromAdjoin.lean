/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Nyll.AlgebraicCurves.FunctionFields.Constants.MemRangeAlgebraMapIsAlgebraic

/-! # A prescribed generator gives a rational-function coordinate

These are purely algebraic constructors. Their inputs concern the same function
`f` as their output coordinate: no independent coordinate or preservation
assumption is introduced. In the geometric application, the hypotheses are
supplied by the full place-order formula for that function.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.FunctionField

/-- The rational function field embeds with a prescribed value outside an algebraically
closed base field. -/
theorem exists_ratFuncAlgHom_apply_X_eq {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] {g : F} (hg : g ∉ Set.range (algebraMap K F)) :
    ∃ φ : RatFunc K →ₐ[K] F, φ RatFunc.X = g := by
  have htr : Transcendental K g := fun h => hg (mem_range_algebraMap_of_isAlgebraic h)
  exact ⟨(IntermediateField.adjoin K ({g} : Set F)).val.comp
      (RatFunc.algEquivOfTranscendental g htr).toAlgHom,
    RatFunc.algEquivOfTranscendental_X g htr⟩

end AlgebraicCurve.FunctionField

namespace AnabelianGeometry.KummerTheory

/-- A transcendental generator of `k(t)` is the image of `X` under a
`k`-algebra automorphism. -/
def ratFuncCoordinateOfAdjoinEqTop
    {k : Type*} [Field k]
    (f : RatFunc k) (hf : Transcendental k f)
    (hgen : IntermediateField.adjoin k {f} = ⊤) :
    RatFunc k ≃ₐ[k] RatFunc k :=
  (RatFunc.algEquivOfTranscendental f hf).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)

@[simp]
theorem ratFuncCoordinateOfAdjoinEqTop_apply_X
    {k : Type*} [Field k]
    (f : RatFunc k) (hf : Transcendental k f)
    (hgen : IntermediateField.adjoin k {f} = ⊤) :
    ratFuncCoordinateOfAdjoinEqTop f hf hgen RatFunc.X = f := by
  change ((RatFunc.algEquivOfTranscendental f hf) RatFunc.X : RatFunc k) = f
  exact RatFunc.algEquivOfTranscendental_X f hf

theorem ratFunc_exists_algEquiv_apply_X_of_adjoin_eq_top
    {k : Type*} [Field k]
    (f : RatFunc k) (hf : Transcendental k f)
    (hgen : IntermediateField.adjoin k {f} = ⊤) :
    ∃ e : RatFunc k ≃ₐ[k] RatFunc k, e RatFunc.X = f :=
  ⟨ratFuncCoordinateOfAdjoinEqTop f hf hgen,
    ratFuncCoordinateOfAdjoinEqTop_apply_X f hf hgen⟩

/-- The `finrank = 1` input already implies the generated subfield is all of
`k(t)`. No separate finite-dimensionality assumption is necessary. -/
theorem ratFunc_exists_algEquiv_apply_X_of_finrank_eq_one
    {k : Type*} [Field k]
    (f : RatFunc k) (hf : Transcendental k f)
    (hdegree : Module.finrank (IntermediateField.adjoin k {f}) (RatFunc k) = 1) :
    ∃ e : RatFunc k ≃ₐ[k] RatFunc k, e RatFunc.X = f := by
  apply ratFunc_exists_algEquiv_apply_X_of_adjoin_eq_top f hf
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp hdegree

end AnabelianGeometry.KummerTheory
