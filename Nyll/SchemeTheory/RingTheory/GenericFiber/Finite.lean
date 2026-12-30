/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.TensorProduct.Finite
import StacksFrontier.RingTheory.Etale.GenericFiniteEtale

/-!
# Generic fibre of a finite domain extension

For a finite extension of domains `C / R`, extending scalars from `R` to a
fraction field `K` identifies the generic fibre `K ⊗[R] C` with a fraction
field `E` of `C`, provided the two fraction-field embeddings are compatible.

The proof regards both sides as localizations of `C` at the image of the
non-zero elements of `R`.  Finiteness makes `C / R` algebraic, so every
non-zero denominator from `C` can be cleared by a non-zero element of `R`.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open scoped TensorProduct

universe uR uC uK uE

/-- Stacks' generic finite étale denominator lemma makes the base
denominators cofinal among the nonzero elements of an algebraic domain. -/
theorem fractionField_isLocalization_of_algebraic
    (R : Type uR) (C : Type uC) (E : Type uE)
    [CommRing R] [IsDomain R] [CommRing C] [IsDomain C]
    [Algebra R C] [Algebra.IsAlgebraic R C]
    [Field E] [Algebra C E] [IsFractionRing C E]
    (hinj : Function.Injective (algebraMap R C)) :
    IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors R)) E := by
  let M := Algebra.algebraMapSubmonoid C (nonZeroDivisors R)
  have hM : M ≤ nonZeroDivisors C := by
    rintro _ ⟨r, hr, rfl⟩
    exact (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (algebraMap R C) hinj) hr
  refine (IsLocalization.iff_of_le_of_exists_dvd M (nonZeroDivisors C) hM ?_).mpr inferInstance
  intro c hc
  obtain ⟨r, hr, hcr⟩ :=
    Stacks.GenericFiniteEtale.exists_dvd_algebraMap (R := R) (nonZeroDivisors.ne_zero hc)
  exact ⟨algebraMap R C r, Algebra.mem_algebraMapSubmonoid_of_mem
    ⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hr⟩, hcr⟩

/-- The generic fibre of a finite extension of domains is its fraction field.

The equivalence is the natural product map induced by `K → E` and `C → E`.
In particular, it preserves the specified embeddings rather than merely
producing an abstract field equivalence. -/
def finiteGenericFiberAlgEquiv
    {R : Type uR} {C : Type uC} {K : Type uK} {E : Type uE}
    [CommRing R] [IsDomain R]
    [CommRing C] [IsDomain C] [Algebra R C] [Module.Finite R C]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra C E] [IsFractionRing C E]
    [Algebra R E] [IsScalarTower R C E]
    [Algebra K E] [IsScalarTower R K E] :
    (K ⊗[R] C) ≃ₐ[K] E := by
  have : FaithfulSMul R C := FaithfulSMul.of_field_isFractionRing R C K E
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors R)) E :=
    fractionField_isLocalization_of_algebraic R C E
      (FaithfulSMul.algebraMap_injective R C)
  have : Algebra.IsPushout R K C E :=
    (Algebra.isPushout_of_isLocalization (nonZeroDivisors R) K C E).symm
  exact Algebra.IsPushout.equiv R K C E

/-- The generic-fibre equivalence is the natural product map on pure
tensors.  Keeping this computation theorem public avoids unfolding the
localization proof when a later component construction must track a
distinguished integral element. -/
@[simp]
theorem finiteGenericFiberAlgEquiv_tmul
    {R : Type uR} {C : Type uC} {K : Type uK} {E : Type uE}
    [CommRing R] [IsDomain R]
    [CommRing C] [IsDomain C] [Algebra R C] [Module.Finite R C]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field E] [Algebra C E] [IsFractionRing C E]
    [Algebra R E] [IsScalarTower R C E]
    [Algebra K E] [IsScalarTower R K E]
    (x : K) (c : C) :
    finiteGenericFiberAlgEquiv
        (R := R) (C := C) (K := K) (E := E) (x ⊗ₜ[R] c) =
      algebraMap K E x * algebraMap C E c := by
  simp only [finiteGenericFiberAlgEquiv, Algebra.IsPushout.equiv_tmul]

end EtaleFundamentalGroups

end
