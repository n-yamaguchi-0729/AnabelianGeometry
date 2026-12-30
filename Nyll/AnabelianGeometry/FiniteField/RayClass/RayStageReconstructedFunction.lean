/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AnabelianGeometry.FiniteField.RayClass.RayStageComparison
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayReconstruction

/-! # Multiplicative reconstruction over fixed stage presentations -/

@[expose] public section

open AlgebraicCurve FunctionField FunctionField.RayClass

namespace AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData

/-- Reconstruct the multiplicative map using the actual moduli and the same
field presentations that define every part of the ray comparison. -/
noncomputable def Comparison.reconstructedFunction
    {k : Type} [baseField : Field k] [baseFinite : Finite k] {source target : Data k}
    (comparison : Comparison source target)
    (sourceBoundary : ∀ w : Places source, ∃ z : Places source,
      z ≠ w ∧ source.modulus z ≠ 0)
    (targetBoundary : ∀ w : Places target, ∃ z : Places target,
      z ≠ w ∧ target.modulus z ≠ 0)
    (sourceNonzero : source.modulus ≠ 0) (targetNonzero : target.modulus ≠ 0) :
    letI := source.field
    letI := target.field
    source.carrier ≃* target.carrier := by
  letI : Field source.carrier := source.field
  letI : Algebra k source.carrier := source.baseAlgebra
  letI : Field target.carrier := target.field
  letI : Algebra k target.carrier := target.baseAlgebra
  let reconstruct := @reconstructedRayFunction k source.carrier k target.carrier
    baseField baseFinite
    source.field source.baseAlgebra source.presentation.ratFuncAlgebra
    source.presentation.ratFuncTower source.presentation.functionField
    source.presentation.principalDivisors baseField baseFinite
    target.field target.baseAlgebra target.presentation.ratFuncAlgebra
    target.presentation.ratFuncTower target.presentation.functionField
    target.presentation.principalDivisors
  let fromModuli := reconstruct source.modulus target.modulus
  let fromPlaces := fromModuli comparison.places
  let fromRay := fromPlaces comparison.ray
  have closure := comparison.localClosure
  have degree := comparison.degree
  dsimp only [LocalClosure, LocalClosureOfFields] at closure
  dsimp only [Degree] at degree
  have assembled := fromRay closure degree
  have result := assembled sourceBoundary targetBoundary sourceNonzero targetNonzero
  with_reducible exact result

end AnabelianGeometry.FiniteField.ArithmeticSection.ConstantStageRayData
