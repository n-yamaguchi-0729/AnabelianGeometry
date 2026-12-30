/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.PuncturedCurves.FinitelyGeneratedMixedPuncturedCurveReconstruction
public import Nyll.GaloisCohomology.FieldTheory.NumberFieldFiniteGeneration

/-! # Mixed hyperbolic reconstruction over finitely generated fields and number fields -/

public section

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Mixed reconstruction with the standard algebraic closure of the
finitely generated field. This includes proper curves of genus at least two. -/
theorem finitelyGeneratedMixedHyperbolicReconstruction
    (k : Type) [Field k] [CharZero k] [Field.FG k] :
    type_of% (@finitelyGeneratedMixedHyperbolicReconstruction_of_isSepClosure k
      (AlgebraicClosure k) _ _ _ _ _ _ _ _) :=
  @finitelyGeneratedMixedHyperbolicReconstruction_of_isSepClosure k
    (AlgebraicClosure k) _ _ _ _ _ _ _ _

/-- Mixed reconstruction over a number field with the specified separable
closure, including proper curves of genus at least two. -/
theorem numberFieldMixedHyperbolicReconstruction_of_isSepClosure
    (k K : Type) [Field k] [NumberField k] :
    type_of% (@finitelyGeneratedMixedHyperbolicReconstruction_of_isSepClosure k K _ _ _) :=
  @finitelyGeneratedMixedHyperbolicReconstruction_of_isSepClosure k K _ _ _

/-- Mixed reconstruction over a number field with its standard algebraic
closure for all hyperbolic sources outside type (1,1). -/
theorem numberFieldMixedHyperbolicReconstruction (k : Type) [Field k] [NumberField k] :
    type_of% (@finitelyGeneratedMixedHyperbolicReconstruction k _ _ _) :=
  @finitelyGeneratedMixedHyperbolicReconstruction k _ _ _

end AnabelianGeometry.ArithmeticIsomorphisms
