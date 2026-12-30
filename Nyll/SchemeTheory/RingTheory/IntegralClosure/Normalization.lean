/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.NoetherNormalization
public import StacksFrontier.RingTheory.Nagata.Japanese.NagataScheme
public import StacksFrontier.RingTheory.Nagata.Polynomial
public import StacksFrontier.RingTheory.Nagata.Shrink

/-!
# Finite normalization

Noether normalization reduces finiteness of integral closure to the N-2 property of a polynomial
ring over a field.
-/

@[expose] public section

private theorem field_isJapanese (k : Type*) [Field k] : IsJapaneseRing k := by
  refine { finite := fun L _ _ _ _ _ ↦ ?_ }
  have hu : nonZeroDivisors k ≤ IsUnit.submonoid k := fun _ hx ↦
    isUnit_iff_ne_zero.mpr (nonZeroDivisors.ne_zero hx)
  have : Module.Finite k (FractionRing k) :=
    Module.Finite.equiv
      (IsLocalization.atUnits k (nonZeroDivisors k) (S := FractionRing k) hu).toLinearEquiv
  have : Module.Finite k L := Module.Finite.trans (FractionRing k) L
  rw [integralClosure_eq_top_iff.mpr (Algebra.IsIntegral.of_finite k L)]
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := k) (A := L)).symm.toLinearEquiv

private theorem mvPolynomial_isJapanese (k : Type*) [Field k] (d : ℕ) :
    IsJapaneseRing (MvPolynomial (Fin d) k) := by
  induction d with
  | zero =>
    exact IsJapaneseRing.of_ringEquiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toRingEquiv
      (field_isJapanese k)
  | succ d ih =>
    have h := (Polynomial.isN1_and_isJapaneseRing (MvPolynomial (Fin d) k)).2 inferInstance ih
    exact IsJapaneseRing.of_ringEquiv (MvPolynomial.finSuccEquiv k d).symm.toRingEquiv h

/-- The integral closure of a finite-type domain over a field in a finite extension of its
fraction field is a finite module. -/
theorem IsIntegralClosure.finite_of_finiteType
    (k A K L C : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [CommRing C] [Algebra C L] [Algebra A C] [IsScalarTower A C L] [IsIntegralClosure C A L] :
    Module.Finite A C := by
  obtain ⟨d, g, hg, hgfinite⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin d) k
  let F := FractionRing R
  let : Algebra R A := g.toRingHom.toAlgebra
  have : Module.Finite R A := hgfinite
  have : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have : Algebra.IsAlgebraic R A := Algebra.IsIntegral.isAlgebraic
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hg
  let : Algebra R K := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr
    ((IsFractionRing.injective A K).comp hg)
  let : Algebra R L := ((algebraMap A L).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r ↦
    IsScalarTower.algebraMap_apply A K L (algebraMap R A r)
  let : Algebra F K := FractionRing.liftAlgebra R K
  have : IsScalarTower R F K := FractionRing.isScalarTower_liftAlgebra R K
  let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R F L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R L r = algebraMap K L (algebraMap F K (algebraMap R F r))
    rw [← IsScalarTower.algebraMap_apply R F K, ← IsScalarTower.algebraMap_apply R K L]
  have : Module.Finite F K := Module.Finite.of_isLocalization R A (nonZeroDivisors R)
  have : Module.Finite F L := Module.Finite.trans K L
  have : Module.Finite R (integralClosure R L) :=
    module_finite_integralClosure_of_isJapaneseRing (mvPolynomial_isJapanese k d) F L
  let : Algebra R C := ((algebraMap A C).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R C L := IsScalarTower.of_algebraMap_eq fun r ↦
    IsScalarTower.algebraMap_apply A C L (algebraMap R A r)
  have : IsIntegralClosure C R L :=
    { algebraMap_injective := IsIntegralClosure.algebraMap_injective C A L
      isIntegral_iff := fun {x} ↦
        (show IsIntegral R x ↔ IsIntegral A x from
          ⟨IsIntegral.tower_top, isIntegral_trans x⟩).trans
          (IsIntegralClosure.isIntegral_iff (A := C) (R := A)) }
  have : Module.Finite R C :=
    Module.Finite.equiv (IsIntegralClosure.equiv R (integralClosure R L) L C).toLinearEquiv
  exact Module.Finite.of_restrictScalars_finite R A C
