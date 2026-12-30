/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Artin.NativeFrobeniusNorm
meta import Nyll.SchemeTheory.Compat.KernelExact

/-!
# Common Frobenius value on the original fixed base
-/

@[expose] public section

universe u v

noncomputable section

namespace FunctionField

open ClassFormation LocalClassFieldTheory KummerTheory CyclicCohomology

variable (k : Type u) (K : Type v) [kField : Field k] [kFinite : Finite k] [KField : Field K]
    [kK : Algebra k K] [kRatK : Algebra (RatFunc k) K] [kRatKTower : IsScalarTower k (RatFunc k) K]
    [kFunctionField : FunctionField k K] [kClosure : Algebra k (SeparableClosure K)]
    [kClosureTower : IsScalarTower k K (SeparableClosure K)]
    (H : FiniteAbstractField Gal(SeparableClosure K/K))
    [fixedBaseRatFuncAlgebra :
      Algebra (RatFunc k) (abstractFixedField K (SeparableClosure K) H.field)]
    [fixedBaseRatFuncTower :
      IsScalarTower k (RatFunc k) (abstractFixedField K (SeparableClosure K) H.field)]
    [fixedBaseFunctionField : FunctionField k (abstractFixedField K (SeparableClosure K) H.field)]

attribute [local instance]
  fixedBaseCommSemiring
  fixedBaseClosureAlgebra
  fixedBaseClosureSMul
  fixedBaseClosureModule
  relativeFixedFieldCommSemiring
  relativeFixedFieldAlgebra
  relativeFixedFieldSMul
  relativeFixedFieldModule
  fixedBaseAmbientTower
  relativeFixedFieldFiniteDimensional
  relativeFixedFieldGalois
  fixedBaseFrobeniusAuxiliaryCommSemiring
  fixedBaseFrobeniusAuxiliaryAlgebra
  fixedBaseFrobeniusAuxiliarySMul
  fixedBaseFrobeniusAuxiliaryModule
  ambientFrobeniusAuxiliaryAlgebra
  relativeFixedFieldAmbientAlgebra
  relativeFixedFieldConstantAlgebra
  relativeFixedFieldConstantTower
  fixedBasePrincipalDivisors
  relativeFixedFieldPrincipalDivisors
  fixedBaseFrobeniusAuxiliaryConstantAlgebra
  ambientFrobeniusAuxiliaryConstantAlgebra

attribute [local instance] nativeFrobeniusExtensionNormal

section IntrinsicLiftValue

variable
    [intrinsicClosureAlgebra :
      Algebra k (SeparableClosure (abstractFixedField K (SeparableClosure K) H.field))]
    [intrinsicClosureRatFuncAlgebra :
      Algebra (RatFunc k) (SeparableClosure (abstractFixedField K (SeparableClosure K) H.field))]
    [fixedBaseClosureConstantTower :
      IsScalarTower k (abstractFixedField K (SeparableClosure K) H.field)
        (SeparableClosure (abstractFixedField K (SeparableClosure K) H.field))]
    [intrinsicClosureRatFuncTower :
      IsScalarTower (RatFunc k) (abstractFixedField K (SeparableClosure K) H.field)
        (SeparableClosure (abstractFixedField K (SeparableClosure K) H.field))]
    [intrinsicClosureConstantRatFuncTower :
      IsScalarTower k (RatFunc k)
        (SeparableClosure (abstractFixedField K (SeparableClosure K) H.field))]


variable
    [ambientClosureRatFuncAlgebra : Algebra (RatFunc k) (SeparableClosure K)]
    [ambientClosureRatFuncTower : IsScalarTower (RatFunc k) K (SeparableClosure K)]
    [ambientClosureConstantRatFuncTower : IsScalarTower k (RatFunc k) (SeparableClosure K)]

private theorem common_value_of_norm_eq (F L M : Type v) {Y : Type*}
    [Field F] [Field L] [Field M] [Algebra k F] [Algebra k L] [Algebra k M]
    [Algebra F L] [Algebra F M] [IsScalarTower k F L] [IsScalarTower k F M]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [FiniteDimensional F M] [Algebra.IsSeparable F M]
    [AlgebraicCurve.HasPrincipalDivisors k F] [AlgebraicCurve.HasPrincipalDivisors k L]
    [AlgebraicCurve.HasPrincipalDivisors k M]
    (φ : L ≃ₐ[F] M) (f g : IdeleClassGroup k F → Y) (z : Y)
    (u : ∀ a : IdeleClassGroup k L,
      (IdeleClassGroup.normalizedDegree (k := k) a).toAdd = 1 →
      g (IdeleClassGroup.norm (k := k) (K := F) (L := L) a) = z)
    (v : ∀ b : IdeleClassGroup k M,
      (IdeleClassGroup.normalizedDegree (k := k) b).toAdd = 1 →
      f (IdeleClassGroup.norm (k := k) (K := F) (L := M) b) = z) :
    ∃ c, f c = z ∧ g c = f c := by
  obtain ⟨a, b, ha, hb, h⟩ :=
    IdeleClassGroup.exists_normalizedDegree_one_norm_eq_of_algEquiv k F L M φ
  have e := (congrArg f h).trans (v b hb)
  exact ⟨_, e, (u a ha).trans e.symm⟩

/-- An actual degree-one norm supplies the same Frobenius value in the two
finite reciprocity maps on the fixed base. -/
theorem exists_common_frobenius_value_of_intrinsicLift
    (T : FiniteGaloisSubextension H.field) [IsMulCommutative T.extensionQuotient]
    (e : SeparableClosure (abstractFixedField K (SeparableClosure K) H.field)
      ≃ₐ[abstractFixedField K (SeparableClosure K) H.field] SeparableClosure K)
    (σ : intrinsicFixedBaseFrobeniusElements k K H T e) :
    let F := abstractFixedField K (SeparableClosure K) H.field
    let σA := intrinsicConstantFrobeniusElementToAmbientFixedField k K H T e σ
    let ambient := fixedFieldArtin k K (SeparableClosure K) H T
    let native := finiteArtin k F (abstractRelativeFixedField K (SeparableClosure K) T.below)
    let z := Group.Abelianization.of
      (abstractExtensionQuotientEquivGaloisGroup K (SeparableClosure K)
        H.field T.field T.below T.normal
        ((fullConstantDegreeData k K (SeparableClosure K)).frobeniusRestriction
          (H.toFiniteResidueAbstractField
            (fullConstantDegreeData k K (SeparableClosure K))) T.field T.below σA))
    ∃ c : IdeleClassGroup k F, ambient c = z ∧ native c = ambient c := by
  intro F σA ambient native z
  let D := fullConstantDegreeData k K (SeparableClosure K)
  let HR := H.toFiniteResidueAbstractField D
  let : (extensionSubgroup HR.field T.field T.below).Normal := T.normal
  let LI := fixedBaseFrobeniusAuxiliaryField k K H T e σ
  let LA := ambientFrobeniusAuxiliaryField k K (SeparableClosure K) H T σA
  let φ : LI ≃ₐ[F] LA := intrinsicConstantFrobeniusFixedFieldEquivAmbientFixedField k K H T e σ
  let : Finite (HR.field.toSubgroup ⧸ extensionSubgroup HR.field T.field T.below) := T.finite
  let S := D.frobeniusFixedField HR T.field T.below σA
  let hSH := D.frobeniusFixedField_le HR T.field T.below σA
  let : IsScalarTower k F LA :=
    relativeFixedField_constantTower k K (SeparableClosure K) H.field S hSH
  let : FiniteDimensional F LA :=
    abstractRelativeFixedField_finiteDimensional K (SeparableClosure K) H.field S hSH H.finite
      (D.frobeniusFixedField_finite HR T.field T.below σA)
  let : FiniteDimensional F LI := φ.symm.toLinearEquiv.finiteDimensional
  let : IsScalarTower k F LI := IsScalarTower.of_algebraMap_eq (R := k) (S := F) (A := LI)
    (fun x => Subtype.ext (IsScalarTower.algebraMap_apply k F (SeparableClosure F) x))
  let : Algebra.IsSeparable F LI :=
    IntermediateField.isSeparable_tower_bot F (K := SeparableClosure F) LI
  let : AlgebraicCurve.HasPrincipalDivisors k LI :=
    (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k F LI).toHasPrincipalDivisors
  let : Algebra.IsSeparable F LA := AlgEquiv.Algebra.isSeparable φ
  let : AlgebraicCurve.HasPrincipalDivisors k LA :=
    (ClassFieldTheory.FunctionField.finiteExtension_isCurveOver k F LA).toHasPrincipalDivisors
  refine common_value_of_norm_eq k F LI LA φ ambient native z ?_ ?_
  · nyll_kernel_exact native_frobenius_norm_eq_ambient k K H T e σ
  · nyll_kernel_exact fixedFieldArtin_frobenius_primeNorm k K (SeparableClosure K) H T σA

end IntrinsicLiftValue

end FunctionField
