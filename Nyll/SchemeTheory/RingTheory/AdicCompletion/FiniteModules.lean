/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import StacksFrontier.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import StacksFrontier.RingTheory.AdicCompletion.FiniteAlgebra

/-! # Adic completeness of finite modules and local algebras -/

@[expose] public section

universe u v

/-- A finite module over a complete Noetherian ring is complete for the same ideal. -/
theorem IsAdicComplete.of_module_finite {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [IsAdicComplete I R] (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : IsAdicComplete I M := by
  refine AdicCompletion.of_bijective_iff.mp
    ⟨AdicCompletion.of_injective_iff.mpr
      (IsHausdorff.of_le_jacobson I M (IsAdicComplete.le_jacobson I)), ?_⟩
  let e := TensorProduct.congr (AdicCompletion.ofAlgEquiv (S := R) I).toLinearEquiv
    (LinearEquiv.refl R M)
  have h :
      (AdicCompletion.ofTensorProduct I M).restrictScalars R ∘ₗ e.toLinearMap =
        AdicCompletion.of I M ∘ₗ (TensorProduct.lid R M).toLinearMap := by
    apply TensorProduct.ext'
    intro r x
    simp only [LinearMap.coe_comp, Function.comp_apply, e, LinearEquiv.coe_toLinearMap,
      LinearMap.restrictScalars_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, AdicCompletion.ofTensorProduct_tmul, TensorProduct.lid_tmul, map_smul]
    change algebraMap R (AdicCompletion I R) r • AdicCompletion.of I M x =
      r • AdicCompletion.of I M x
    rw [IsScalarTower.algebraMap_smul]
  intro y
  obtain ⟨z, rfl⟩ := (AdicCompletion.ofTensorProduct_surjective_of_finite I M).comp e.surjective y
  exact ⟨TensorProduct.lid R M z, (LinearMap.congr_fun h z).symm⟩

open IsLocalRing in
/-- A finite local algebra over a complete Noetherian local ring is complete
for its maximal ideal. -/
theorem IsLocalRing.isAdicComplete_of_module_finite {𝒪 : Type u} {T : Type v}
    [CommRing 𝒪] [IsNoetherianRing 𝒪] [IsLocalRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
    [CommRing T] [Algebra 𝒪 T] [Module.Finite 𝒪 T] [IsLocalRing T] [IsLocalHom (algebraMap 𝒪 T)] :
    IsAdicComplete (maximalIdeal T) T := by
  let I := (maximalIdeal 𝒪).map (algebraMap 𝒪 T)
  have hComplete : IsAdicComplete I T :=
    (IsAdicComplete.map_algebraMap_iff (maximalIdeal 𝒪) T).mpr
      (IsAdicComplete.of_module_finite (maximalIdeal 𝒪) T)
  obtain ⟨e⟩ :=
    (AdicCompletion.nonempty_algEquiv_map_and_finite (R := 𝒪) (S := T)
      (maximalIdeal 𝒪).fg_of_isNoetherianRing).1
  have hmap : e ∘ AdicCompletion.of (maximalIdeal T) T = AdicCompletion.of I T := by
    funext x
    change e (AdicCompletion.of (maximalIdeal T) T x) = AdicCompletion.of I T x
    simpa only [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      using e.commutes x
  apply AdicCompletion.of_bijective_iff.mp
  apply (e.bijective.of_comp_iff' _).mp
  rw [hmap]
  exact AdicCompletion.of_bijective_iff.mpr hComplete
