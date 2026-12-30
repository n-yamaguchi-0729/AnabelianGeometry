/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.GrothendieckConjecture.MStep.NumberField.MixedQuotient.MixedOpenCurveIsom
public import Nyll.GaloisCohomology.FieldTheory.NumberFieldFiniteGeneration

/-! # Number-field forms of the mixed and three-step reconstruction theorems -/

public section

namespace AnabelianGeometry.ArithmeticIsomorphisms

/-- Unique realization of the étale mixed abelian action over a number field,
excluding the once-punctured elliptic type. -/
theorem numberFieldEtaleMixedOpenCurveReconstruction
    (k : Type) [Field k] [NumberField k] :
    type_of% (@finitelyGeneratedEtaleMixedOpenCurveReconstruction k _ _ _) :=
  @finitelyGeneratedEtaleMixedOpenCurveReconstruction k _ _ _

/-- The corresponding equivalence with the image of étale mixed outer actions. -/
@[expose]
noncomputable def numberFieldEtaleMixedOpenCurveIsomEquiv
    (k : Type) [Field k] [NumberField k] :=
  @finitelyGeneratedEtaleMixedOpenCurveIsomEquiv k _ _ _

/-- Unique realization of the tame mixed abelian action over a number field,
excluding the once-punctured elliptic type. -/
theorem numberFieldTameMixedOpenCurveReconstruction
    (k : Type) [Field k] [NumberField k] :
    type_of% (@finitelyGeneratedTameMixedOpenCurveReconstruction k _ _ _) :=
  @finitelyGeneratedTameMixedOpenCurveReconstruction k _ _ _

/-- The corresponding equivalence with the image of tame mixed outer actions. -/
@[expose]
noncomputable def numberFieldTameMixedOpenCurveIsomEquiv
    (k : Type) [Field k] [NumberField k] :=
  @finitelyGeneratedTameMixedOpenCurveIsomEquiv k _ _ _

/-- Unique realization of the étale three-step abelian action over a number field,
for every hyperbolic type. -/
theorem numberFieldEtaleThreeStepOpenCurveReconstruction
    (k : Type) [Field k] [NumberField k] :
    type_of% (@finitelyGeneratedEtaleThreeStepOpenCurveReconstruction_of_hyperbolic k _ _ _) :=
  @finitelyGeneratedEtaleThreeStepOpenCurveReconstruction_of_hyperbolic k _ _ _

/-- The corresponding equivalence with the image of étale three-step outer actions. -/
@[expose]
noncomputable def numberFieldEtaleThreeStepOpenCurveIsomEquiv
    (k : Type) [Field k] [NumberField k] :=
  @finitelyGeneratedEtaleThreeStepOpenCurveIsomEquiv_of_hyperbolic k _ _ _

/-- Unique realization of the tame three-step abelian action over a number field,
for every hyperbolic type. -/
theorem numberFieldTameThreeStepOpenCurveReconstruction
    (k : Type) [Field k] [NumberField k] :
    type_of% (@finitelyGeneratedTameThreeStepOpenCurveReconstruction_of_hyperbolic k _ _ _) :=
  @finitelyGeneratedTameThreeStepOpenCurveReconstruction_of_hyperbolic k _ _ _

/-- The corresponding equivalence with the image of tame three-step outer actions. -/
@[expose]
noncomputable def numberFieldTameThreeStepOpenCurveIsomEquiv
    (k : Type) [Field k] [NumberField k] :=
  @finitelyGeneratedTameThreeStepOpenCurveIsomEquiv_of_hyperbolic k _ _ _

end AnabelianGeometry.ArithmeticIsomorphisms
