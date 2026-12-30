/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Tensor products of lattices cut out by a generic subspace -/

@[expose] public section

open scoped TensorProduct nonZeroDivisors

namespace SchemeTheory.SaturatedLattice

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M]

local notation "V" => K ⊗[R] M

/-- The preimage of a subspace under scalar extension. -/
def lattice (C : Submodule K V) : Submodule R M :=
  (C.restrictScalars R).comap (TensorProduct.mk R K M 1)

/-- The canonical comparison from the integral to the generic tensor square. -/
def tensorComparison (R K M : Type*) [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] : M ⊗[R] M →ₗ[R] (K ⊗[R] M) ⊗[K] (K ⊗[R] M) :=
  ((TensorProduct.AlgebraTensorModule.distribBaseChange R K M M).toLinearMap.restrictScalars R)
    ∘ₗ TensorProduct.mk R K (M ⊗[R] M) 1

@[simp] theorem tensorComparison_tmul (x y : M) :
    tensorComparison R K M (x ⊗ₜ[R] y) = (1 ⊗ₜ[R] x) ⊗ₜ[K] (1 ⊗ₜ[R] y) := by
  change TensorProduct.AlgebraTensorModule.distribBaseChange R K M M
    (1 ⊗ₜ[R] (x ⊗ₜ[R] y)) = _
  exact TensorProduct.AlgebraTensorModule.distribBaseChange_tmul R K x y 1

private def genericQuotient (C : Submodule K V) : M →ₗ[R] V ⧸ C :=
  (C.mkQ.restrictScalars R) ∘ₗ TensorProduct.mk R K M 1

private theorem exact_lattice_quotient (C : Submodule K V) :
    Function.Exact (lattice C).subtype (genericQuotient C) := by
  apply LinearMap.exact_iff.mpr
  rw [Submodule.range_subtype]
  ext m
  change C.mkQ (1 ⊗ₜ[R] m) = 0 ↔ (1 ⊗ₜ[R] m : V) ∈ C
  exact Submodule.Quotient.mk_eq_zero C

private def rightQuotientComparison (C : Submodule K V) :
    (V ⧸ C) ⊗[R] M ≃ₗ[R] (V ⧸ C) ⊗[K] V :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R K K (V ⧸ C) M).symm.restrictScalars R

private def leftQuotientComparison (C : Submodule K V) :
    M ⊗[R] (V ⧸ C) ≃ₗ[R] V ⊗[K] (V ⧸ C) :=
  (TensorProduct.comm R M (V ⧸ C)).trans ((rightQuotientComparison C).trans
    ((TensorProduct.comm K (V ⧸ C) V).restrictScalars R))

private theorem rightQuotientComparison_comp (C : Submodule K V) :
    (rightQuotientComparison C).toLinearMap ∘ₗ (genericQuotient C).rTensor M =
      (C.mkQ.rTensor V).restrictScalars R ∘ₗ tensorComparison R K M := by
  apply TensorProduct.ext'
  intro a b
  change (TensorProduct.AlgebraTensorModule.cancelBaseChange R K K (V ⧸ C) M).symm
    (((genericQuotient C).rTensor M) (a ⊗ₜ[R] b)) =
    C.mkQ.rTensor V (tensorComparison R K M (a ⊗ₜ[R] b))
  rw [LinearMap.rTensor_tmul, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
    tensorComparison_tmul, LinearMap.rTensor_tmul]
  rfl

private theorem leftQuotientComparison_comp (C : Submodule K V) :
    (leftQuotientComparison C).toLinearMap ∘ₗ (genericQuotient C).lTensor M =
      (C.mkQ.lTensor V).restrictScalars R ∘ₗ tensorComparison R K M := by
  apply TensorProduct.ext'
  intro a b
  change TensorProduct.comm K (V ⧸ C) V
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R K K (V ⧸ C) M).symm
      (TensorProduct.comm R M (V ⧸ C) (((genericQuotient C).lTensor M) (a ⊗ₜ[R] b)))) =
    C.mkQ.lTensor V (tensorComparison R K M (a ⊗ₜ[R] b))
  rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, TensorProduct.comm_tmul,
    tensorComparison_tmul, LinearMap.lTensor_tmul]
  rfl

private theorem mkQ_subtype_apply (C : Submodule K V) (c : C) : C.mkQ (c : V) = 0 :=
  (Submodule.Quotient.mk_eq_zero C).mpr c.property

private theorem rTensor_mkQ_comp (C : Submodule K V) :
    (C.mkQ.rTensor V) ∘ₗ TensorProduct.map C.subtype C.subtype = 0 := by
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
    Submodule.subtype_apply, mkQ_subtype_apply, TensorProduct.zero_tmul, LinearMap.zero_apply]

private theorem lTensor_mkQ_comp (C : Submodule K V) :
    (C.mkQ.lTensor V) ∘ₗ TensorProduct.map C.subtype C.subtype = 0 := by
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
    Submodule.subtype_apply, mkQ_subtype_apply, TensorProduct.tmul_zero, LinearMap.zero_apply]

theorem tensor_mem_range_of_exact [Module.Flat R M] {U : Type*} [AddCommGroup U]
    [Module R U] [Module.Flat R U] (B : Submodule R M) [Module.Flat R B] (f : M →ₗ[R] U)
    (he : Function.Exact B.subtype f) {z : M ⊗[R] M}
    (h₁ : f.rTensor M z = 0) (h₂ : f.lTensor M z = 0) :
    z ∈ LinearMap.range (TensorProduct.map B.subtype B.subtype) := by
  have hRight : Function.Exact (B.subtype.rTensor M) (f.rTensor M) :=
    Module.Flat.rTensor_exact M (f := B.subtype) (g := f) he
  obtain ⟨w, hw⟩ := (hRight z).mp h₁
  have hi : Function.Injective (B.subtype.rTensor U) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := U) B.subtype B.subtype_injective
  have hw' : f.lTensor ↥B w = 0 := by
    apply hi
    rw [map_zero]
    calc
      (B.subtype.rTensor U) (f.lTensor ↥B w) =
          (f.lTensor M) (B.subtype.rTensor M w) :=
        DFunLike.congr_fun ((LinearMap.rTensor_comp_lTensor ↥B B.subtype f).trans
          (LinearMap.lTensor_comp_rTensor ↥B B.subtype f).symm) w
      _ = 0 := by rw [hw, h₂]
  have hLeft : Function.Exact (B.subtype.lTensor ↥B) (f.lTensor ↥B) :=
    Module.Flat.lTensor_exact ↥B (f := B.subtype) (g := f) he
  obtain ⟨w', hw'₂⟩ := (hLeft w).mp hw'
  refine ⟨w', ?_⟩
  calc
    TensorProduct.map B.subtype B.subtype w' =
        (B.subtype.rTensor M) (B.subtype.lTensor ↥B w') :=
      DFunLike.congr_fun (LinearMap.rTensor_comp_lTensor ↥B B.subtype B.subtype).symm w'
    _ = z := by rw [hw'₂, hw]

/-- The integral tensor square has no extra elements whose generic image is in `C ⊗ C`. -/
theorem mem_range_tensor_map_of_generic_mem (C : Submodule K V)
    [Module.Flat R K] [Module.Flat R M] [Module.Flat R ↥(lattice C)] {z : M ⊗[R] M}
    (hz : tensorComparison R K M z ∈ LinearMap.range (TensorProduct.map C.subtype C.subtype)) :
    z ∈ LinearMap.range (TensorProduct.map (lattice C).subtype (lattice C).subtype) := by
  have : Module.Flat R (V ⧸ C) := Module.Flat.trans R K _
  obtain ⟨zK, hzK⟩ := hz
  refine tensor_mem_range_of_exact (lattice C) (genericQuotient C) (exact_lattice_quotient C) ?_ ?_
  · apply (rightQuotientComparison C).injective
    rw [map_zero]
    change ((rightQuotientComparison C).toLinearMap ∘ₗ (genericQuotient C).rTensor M) z = 0
    rw [rightQuotientComparison_comp, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      ← hzK, ← LinearMap.comp_apply, rTensor_mkQ_comp, LinearMap.zero_apply]
  · apply (leftQuotientComparison C).injective
    rw [map_zero]
    change ((leftQuotientComparison C).toLinearMap ∘ₗ (genericQuotient C).lTensor M) z = 0
    rw [leftQuotientComparison_comp, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      ← hzK, ← LinearMap.comp_apply, lTensor_mkQ_comp, LinearMap.zero_apply]

/-- Clearing denominators recovers the original generic subspace. -/
theorem lattice_baseChange [IsDomain R] [IsFractionRing R K] (C : Submodule K V) :
    (lattice C).baseChange K = C := by
  refine le_antisymm (Submodule.baseChange_le_iff_le_comap.mpr le_rfl) ?_
  intro x hx
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K M 1) x
  have hm : m ∈ lattice C := by
    change TensorProduct.mk R K M 1 m ∈ C
    rw [← hs]
    exact (IsLocalization.smul_mem_iff (s := s)).2 hx
  apply (IsLocalization.smul_mem_iff (s := s)).1
  rw [hs]
  exact Submodule.tmul_mem_baseChange_of_mem 1 hm

end SchemeTheory.SaturatedLattice
