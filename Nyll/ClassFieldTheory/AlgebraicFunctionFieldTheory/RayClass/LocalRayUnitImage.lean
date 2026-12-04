/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.Basic
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayDegree
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.LocalRayEmbedding
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinRamification
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RayArtinSeparation
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.AbsoluteFiniteQuotients
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Ordinary local Artin unit images in the original ray quotient

The same original ordinary-inertia image, projected to the actual ray quotient,
is the image of the existing ordinary-unit subgroup of the local ray factor.
This field-level computation is shared by the scheme and coefficient-change
consumers without redefining either the local group or its Artin map.
-/

@[expose] public section

open AlgebraicCurve LocalClassFieldTheory

namespace FunctionField.RayClass

/-- The local-unit image calculation is made over the original abstract
function field before its scheme realization is substituted. -/
theorem placeArtinUnitImage_map_rayQuotient
    {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] [HasPrincipalDivisors k K]
    (m : Modulus k K) (v : Place k K) :
    (FunctionField.RayClass.placeArtinUnitImage v 0).map
        (QuotientGroup.mk' (FunctionField.RayClass.artinRaySubgroup m)) =
      (FunctionField.RayClass.localRayFactorUnits m v).map
        (FunctionField.RayClass.localRayAbsoluteArtin m v) := by
  rw [FunctionField.RayClass.placeArtinUnitImage,
    FunctionField.RayClass.localRayFactorUnits, Subgroup.map_map, Subgroup.map_map]
  apply congrArg (fun f : v.adicCompletionˣ →*
      localAbsoluteAbelianProfinite K ⧸ FunctionField.RayClass.artinRaySubgroup m =>
    (FunctionField.RayClass.localHigherUnitGroup v 0).map f)
  apply MonoidHom.ext
  intro x
  exact (FunctionField.RayClass.localRayAbsoluteArtin_mk m v x).symm

end FunctionField.RayClass
