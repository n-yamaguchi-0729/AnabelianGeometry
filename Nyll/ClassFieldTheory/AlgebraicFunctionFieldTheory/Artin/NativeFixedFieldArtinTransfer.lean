/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.FixedFieldArtinTransfer
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.NativePresentation
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.FixedFieldBaseCompatibility
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Fields.FiniteExtensionCurve

/-!
# Native Artin inclusion and the original finite transfer

The intrinsic abstract base has actual degree one over the original field.
Its Galois-group comparison is therefore the original scalar restriction.
Transporting the proved fixed-field transfer through this comparison gives
a map on native Galois abelianizations, independently of reciprocity.

For an actual finite fixed base and an abelian extension above it which is
normal over the original field, native Artin symbols commute with actual
idele-class inclusion and this original group transfer. The Galois group
over the original field need not be abelian.
-/

@[expose] public section

universe u v

noncomputable section

namespace FunctionField

open ClassFormation LocalClassFieldTheory KummerTheory CyclicCohomology

section NativeArtin

variable (k : Type u) (K : Type v) [Field k] [Finite k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] [AlgebraicCurve.HasPrincipalDivisors k K]
    [Algebra k (SeparableClosure K)] [Algebra (RatFunc k) (SeparableClosure K)]
    [IsScalarTower k K (SeparableClosure K)]
    [IsScalarTower (RatFunc k) K (SeparableClosure K)]
    [IsScalarTower k (RatFunc k) (SeparableClosure K)]

-- Use the same relative field and scalar actions as the upper Artin comparison.
attribute [local instance]
  fixedBaseCommSemiring relativeFixedFieldAlgebra relativeFixedFieldSMul
  relativeFixedFieldModule fixedBaseAmbientTower relativeFixedFieldFiniteDimensional
  relativeFixedFieldGalois relativeFixedFieldAmbientAlgebra relativeFixedFieldConstantAlgebra
  relativeFixedFieldConstantTower fixedBasePrincipalDivisors relativeFixedFieldPrincipalDivisors

/-- Native reciprocity carries actual idele-class inclusion to the original
finite transfer. Only the upper relative quotient is required to be abelian;
the quotient over `K` may be nonabelian. -/
theorem finiteArtin_baseChange_transfer_of_fixedField
    (H : FiniteAbstractField Gal(SeparableClosure K/K))
    (T : FiniteGaloisSubextension H.field)
    [T.field.toSubgroup.Normal] [IsMulCommutative T.extensionQuotient] :
    let F := abstractFixedField K (SeparableClosure K) H.field
    let E := abstractFixedField K (SeparableClosure K) T.field
    have _ : FiniteDimensional K F :=
      abstractFixedField_finiteDimensional K (SeparableClosure K) H.field H.finite
    have _ : FiniteDimensional K E :=
      abstractFixedField_finiteDimensional K (SeparableClosure K) T.field
        T.toFiniteAbstractFieldExtension.field.finite
    have _ : IsGalois K E := IsGalois.of_fixedField_normal_subgroup T.field.toSubgroup
    have _ : AlgebraicCurve.HasPrincipalDivisors k E :=
      (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k K E).toHasPrincipalDivisors
    ∀ c : IdeleClassGroup k K,
      finiteArtin k F (abstractRelativeFixedField K (SeparableClosure K) T.below)
          (IdeleClassGroup.baseChange (k := k) (K := K) (L := F) c) =
        nativeFixedFieldAbelianizedTransfer K H T (finiteArtin k K E c) := by
  intro F E hKF hKE hKEgal hEprincipal c
  let cF : IdeleClassGroup k F := IdeleClassGroup.baseChange (k := k) (K := K) (L := F) c
  have hUpper := finiteArtin_eq_fixedFieldArtin k K H T cF
  let S := finiteAbstractFieldOverIntrinsicBase K H
  let B := intrinsicFiniteAbstractBase K
  let F₀ := abstractFixedField K (SeparableClosure K) B.field
  have hTB : T.field.toSubgroup ≤ B.field.toSubgroup := T.below.trans S.below
  have hTnormal : (extensionSubgroup B.field T.field hTB).Normal := inferInstance
  have hTfinite : Finite (B.field.toSubgroup ⧸ extensionSubgroup B.field T.field hTB) :=
    (finiteAbstractFieldOverIntrinsicBase K T.toFiniteAbstractFieldExtension.field).finiteQuotient
  let U : FiniteGaloisSubextension B.field := ⟨T.field, hTB, hTnormal, hTfinite⟩
  have hKF₀ : FiniteDimensional K F₀ :=
    (finiteGaloisBaseFixedFieldEquiv K).toLinearEquiv.finiteDimensional
  let c₀ : IdeleClassGroup k F₀ :=
    IdeleClassGroup.baseChange (k := k) (K := K) (L := F₀) c
  let b := fixedFieldArtin k K (SeparableClosure K) B U c₀
  have hLower := finiteArtin_eq_intrinsicFixedField_restrict k K T.field hTB
    (hSnormal := hTnormal) (hSfinite := hTfinite) c
  have hAmbient := fixedFieldArtin_baseChange_originalTransfer
    k K (SeparableClosure K) S T (hTnormal := hTnormal) (hTfinite := hTfinite) c
  -- Scalar restriction is the forward map of the degree-one equivalence.
  have hCancel := nativeFixedFieldAbelianizedTransfer_intrinsic K H T b
  have hMap := congrArg (nativeFixedFieldAbelianizedTransfer K H T) hLower.symm
  with_reducible_and_instances
    exact hUpper.trans (hAmbient.trans (hCancel.symm.trans hMap))

end NativeArtin

end FunctionField
