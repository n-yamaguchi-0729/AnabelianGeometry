/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.FieldIsomorphismRayNaturality
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.DegreeOneRayFrobenius
public import Nyll.GaloisCohomology.Topology.SuppliedFieldIsoGalois

/-! # Native Galois maps and ray Frobenius under a field isomorphism -/

@[expose] public section

universe u v w

noncomputable section

open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian

namespace FunctionField

section NativeFields

variable {K : Type u} {F : Type v} [Field K] [Field F]

/-- The native class-field-theoretic Galois equivalence is exactly the
Galois conjugation of the same specified fields and native closure map. -/
theorem nativeFieldIsoGaloisEquiv_eq_supplied
    (τ : K ≃+* F) (a : SeparableClosure K ≃+* SeparableClosure F)
    (ha : ∀ x : K, a (algebraMap K (SeparableClosure K) x) =
      algebraMap F (SeparableClosure F) (τ x)) :
    nativeFieldIsoGaloisEquiv τ a ha =
      GaloisCohomology.suppliedFieldIsoGaloisEquiv τ a ha := by
  ext γ x
  rw [nativeFieldIsoGaloisEquiv_apply,
    GaloisCohomology.suppliedFieldIsoGaloisEquiv_apply]

end NativeFields

namespace RayClass

section FieldIsomorphism

variable {k : Type u} {K : Type v} {F : Type w}
  [Field k] [Field K] [Field F]
  [Algebra k K] [Algebra k F] (τ : K ≃ₐ[k] F)

variable (m : Modulus k K) (n : Modulus k F)
  (hm : ∀ v, m v ≤ 1) (hn : fieldIsoRayModulus τ m = n)

variable [HasPrincipalDivisors k K] [HasPrincipalDivisors k F]

variable [Finite k]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  (a : SeparableClosure K ≃+* SeparableClosure F)
  (ha : ∀ x : K, a (algebraMap K (SeparableClosure K) x) =
    algebraMap F (SeparableClosure F) (τ x))

/-- The specified native field and closure isomorphisms carry every
interior arithmetic Frobenius to the Frobenius at the actual matched place. -/
theorem fieldIsoNativeRayHom_arithmeticFrobenius
    (w : Place k F) (hw : m (fieldIsoPlaceRestrict τ w) = 0) :
    fieldIsoNativeRayHom τ m n hm hn a ha
        (arithmeticRayFrobenius m (fieldIsoPlaceRestrict τ w) hw) =
      arithmeticRayFrobenius n w
        ((congrArg (fun d : Modulus k F => d w) hn).symm.trans hw) := by
  let : Algebra K F := τ.toRingHom.toAlgebra
  have : IsScalarTower k K F :=
    IsScalarTower.of_algebraMap_eq (fun x => (τ.commutes x).symm)
  let e := fieldIsoAsAlgEquiv τ.toRingEquiv
  have : FiniteDimensional K F :=
    FiniteDimensional.of_surjective e.toLinearMap e.surjective
  have : IsGalois K F := IsGalois.of_algEquiv e
  have hdegree : Module.finrank K F = 1 := by
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
  let : Algebra K (SeparableClosure F) :=
    ((algebraMap F (SeparableClosure F)).comp τ.toRingHom).toAlgebra
  have : IsScalarTower K F (SeparableClosure F) := IsScalarTower.of_algebraMap_eq' rfl
  exact degreeOneRayHom_arithmeticFrobenius k K F hdegree
    (fieldIsoClosureBackEquiv τ.toRingEquiv a ha) m n hm hn w hw

end FieldIsomorphism

end RayClass

end FunctionField
