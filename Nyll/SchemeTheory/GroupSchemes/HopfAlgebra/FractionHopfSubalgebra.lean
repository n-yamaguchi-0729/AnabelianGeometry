/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.BaseChangeStructure
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.SaturatedLattice
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Subalgebras
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Kernels
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Integral Hopf subalgebras cut out by generic Hopf morphisms -/

@[expose] public section

open scoped TensorProduct nonZeroDivisors
open SchemeTheory.HopfSubalgebras.ReducedCase

namespace HopfAlgebra

variable {R K A : Type*} [CommRing R]
variable [Field K] [Algebra R K] [CommRing A] [HopfAlgebra R A]

local notation "Aₖ" => K ⊗[R] A

/-- The elements of the integral algebra lying in a selected generic subalgebra. -/
def fractionLattice (C : Subalgebra K Aₖ) : Subalgebra R A :=
  (C.restrictScalars R).comap Algebra.TensorProduct.includeRight

private theorem fractionLattice_toSubmodule (C : Subalgebra K Aₖ) :
    (fractionLattice C).toSubmodule = SchemeTheory.SaturatedLattice.lattice C.toSubmodule := rfl

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

/-- A Hopf morphism on the generic fibre defines an actual finite integral
Hopf subalgebra by taking the intersection of its image with the integral algebra. -/
theorem exists_fractionLattice_hopfAlgebra [Module.Finite R A] [Module.Flat R A]
    {D : Type*} [CommRing D] [HopfAlgebra K D] (g : D →ₐc[K] Aₖ) :
    let C := (g : D →ₐ[K] Aₖ).range
    let B := fractionLattice C
    ∃ (hB : HopfAlgebra R B)
      (q : @BialgHom R B A _ _ hB.toBialgebra.toAlgebra _ _
        hB.toBialgebra.toCoalgebra.toCoalgebraStruct _),
      hB.toBialgebra.toAlgebra = (inferInstance : Algebra R B) ∧
        ∀ x : B, (@BialgHom.toMonoidHom R B A _ _ hB.toBialgebra.toAlgebra _ _
          hB.toBialgebra.toCoalgebra.toCoalgebraStruct _ q) x = x.val := by
  intro C B
  let : Module.Finite R B := Module.Finite.of_injective B.val.toLinearMap Subtype.val_injective
  let : Module.IsTorsionFree R B := inferInstanceAs (Module.IsTorsionFree R B.toSubmodule)
  let : Module.Free R B := Module.free_of_finite_type_torsion_free'
  let : Module.Flat R K := IsLocalization.flat K R⁰
  have hCcomul (x : Aₖ) (hx : x ∈ C) : Coalgebra.comul (R := K) x ∈
      LinearMap.range (TensorProduct.map C.toSubmodule.subtype C.toSubmodule.subtype) := by
    obtain ⟨a, rfl⟩ := hx
    let r := (g : D →ₐ[K] Aₖ).rangeRestrict.toLinearMap
    refine ⟨TensorProduct.map r r (Coalgebra.comul (R := K) a), ?_⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    exact CoalgHomClass.map_comp_comul_apply g a
  have hΔ (x : A) (hx : x ∈ B) : Coalgebra.comul (R := R) x ∈
      Submodule.span R {t | ∃ a ∈ B, ∃ b ∈ B, t = a ⊗ₜ[R] b} := by
    let : Module.Flat R (SchemeTheory.SaturatedLattice.lattice C.toSubmodule) := by
      rw [← fractionLattice_toSubmodule]
      infer_instance
    have hz : SchemeTheory.SaturatedLattice.tensorComparison R K A (Coalgebra.comul (R := R) x) ∈
        LinearMap.range (TensorProduct.map C.toSubmodule.subtype C.toSubmodule.subtype) := by
      change TensorProduct.AlgebraTensorModule.distribBaseChange R K A A
        (1 ⊗ₜ[R] Coalgebra.comul (R := R) x) ∈ _
      rw [← comul_one_tmul]
      exact hCcomul _ hx
    have hm := SchemeTheory.SaturatedLattice.mem_range_tensor_map_of_generic_mem C.toSubmodule hz
    rw [← fractionLattice_toSubmodule, TensorProduct.range_map_eq_span_tmul] at hm
    apply Submodule.span_mono _ hm
    rintro t ⟨a, b, rfl⟩
    exact ⟨a.val, a.property, b.val, b.property, rfl⟩
  have hS (x : A) (hx : x ∈ B) : antipode R x ∈ B := by
    change (1 ⊗ₜ[R] antipode R x : Aₖ) ∈ C
    change (1 ⊗ₜ[R] x : Aₖ) ∈ C at hx
    rw [← antipode_one_tmul]
    obtain ⟨a, ha⟩ := hx
    exact ⟨antipode K a, (HopfAlgebra.map_antipode g a).trans (congrArg (antipode K) ha)⟩
  let hB := InducedStructure.hopfAlgebra B hΔ hS
  let : HopfAlgebra R B := hB
  refine ⟨hB, BialgHom.ofAlgHom B.val ?_ ?_, rfl, fun _ ↦ rfl⟩
  · exact AlgHom.ext (InducedStructure.val_counit B hΔ hS)
  · exact AlgHom.ext fun x ↦ (InducedStructure.val_comul B hΔ hS x).symm

end HopfAlgebra
