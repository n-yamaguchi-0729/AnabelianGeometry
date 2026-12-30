/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Flat.Basic

/-! # Restricting a coproduct and antipode to a flat subalgebra -/

@[expose] public section

namespace SchemeTheory.HopfSubalgebras.FiniteGeneration

open scoped TensorProduct

universe u v

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]

/-- Tensor squares of subalgebras have the expected image in the ambient tensor square. -/
theorem tensorRange_iff (B : Subalgebra k H) (z : H ⊗[k] H) :
    z ∈ (Algebra.TensorProduct.map B.val B.val).range ↔
      z ∈ Submodule.span k {t : H ⊗[k] H | ∃ a ∈ B, ∃ b ∈ B, t = a ⊗ₜ[k] b} := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul a b => exact Submodule.subset_span ⟨a.val, a.property, b.val, b.property, rfl⟩
    | add a b ea eb => rw [map_add]; exact Submodule.add_mem _ ea eb
  · intro hz
    change z ∈ (Algebra.TensorProduct.map B.val B.val).range.toSubmodule
    refine Submodule.span_le.mpr ?_ hz
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩ : B) ⊗ₜ[k] (⟨b, hb⟩ : B), rfl⟩

end SchemeTheory.HopfSubalgebras.FiniteGeneration

namespace SchemeTheory.HopfSubalgebras.ReducedCase

open scoped TensorProduct

universe u v w

namespace InducedStructure

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  (K : Subalgebra k H) [Module.Flat k H] [Module.Flat k K]
  (hΔ : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
    Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
  (hS : ∀ x ∈ K, HopfAlgebra.antipode k x ∈ K)

theorem square_inj : Function.Injective (Algebra.TensorProduct.map K.val K.val) :=
  TensorProduct.map_injective_of_flat_flat K.val.toLinearMap K.val.toLinearMap
    Subtype.val_injective Subtype.val_injective

/-- Over a general flat base the restricted coproduct is already an algebra map.
Its range factorization also gives uniqueness. -/
noncomputable def coproduct : K →ₐ[k] K ⊗[k] K :=
  let j := Algebra.TensorProduct.map K.val K.val
  let d := (Bialgebra.comulAlgHom k H).comp K.val
  (AlgEquiv.ofInjective j (square_inj K)).symm.toAlgHom.comp
    (d.codRestrict j.range fun x => by
      change Coalgebra.comul (R := k) x.val ∈ j.range.toSubmodule
      refine Submodule.span_le.mpr ?_ (hΔ x x.property)
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩ : K) ⊗ₜ[k] (⟨b, hb⟩ : K), rfl⟩)

theorem square (x : K) :
    TensorProduct.map K.val.toLinearMap K.val.toLinearMap (coproduct K hΔ x) =
      Coalgebra.comul (R := k) x.val := by
  let j := Algebra.TensorProduct.map K.val K.val
  let e := AlgEquiv.ofInjective j (square_inj K)
  have h : Coalgebra.comul (R := k) x.val ∈ j.range := by
    change Coalgebra.comul (R := k) x.val ∈ j.range.toSubmodule
    refine Submodule.span_le.mpr ?_ (hΔ x x.property)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨(⟨a, ha⟩ : K) ⊗ₜ[k] (⟨b, hb⟩ : K), rfl⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_, h⟩)

/-- Restrict the bialgebra structure to the stable subalgebra. -/
@[instance_reducible] noncomputable def restricted : Bialgebra k K := by
  let i := K.val.toLinearMap
  let d := (coproduct K hΔ).toLinearMap
  let c := (Bialgebra.counitAlgHom k H).comp K.val
  have hi : Function.Injective i := Subtype.val_injective
  have hd : TensorProduct.map i i ∘ₗ d = (Coalgebra.comul (R := k)) ∘ₗ i :=
    LinearMap.ext (square K hΔ)
  refine Bialgebra.ofAlgHom (coproduct K hΔ) c ?_ ?_ ?_
  · apply AlgHom.ext
    intro x
    apply TensorProduct.map_injective_of_flat_flat i (TensorProduct.map i i) hi (square_inj K)
    change TensorProduct.map i (TensorProduct.map i i)
      (TensorProduct.assoc k K K K (d.rTensor K (d x))) =
      TensorProduct.map i (TensorProduct.map i i) (d.lTensor K (d x))
    rw [TensorProduct.map_map_assoc, LinearMap.map_rTensor, LinearMap.map_lTensor, hd,
      ← LinearMap.rTensor_map, ← LinearMap.lTensor_map]
    have hx : TensorProduct.map i i (d x) = Coalgebra.comul (R := k) x.val := square K hΔ x
    rw [hx, Coalgebra.coassoc_apply]
  · apply AlgHom.ext
    intro x
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := k) i hi
    change i.lTensor k (c.toLinearMap.rTensor K (d x)) = i.lTensor k ((1 : k) ⊗ₜ[k] x)
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.lTensor_tmul]
    have h := Coalgebra.rTensor_counit_comul (R := k) x.val
    rw [← square K hΔ x, LinearMap.rTensor_map] at h
    exact h
  · apply AlgHom.ext
    intro x
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := k) i hi
    change i.rTensor k (c.toLinearMap.lTensor K (d x)) = i.rTensor k (x ⊗ₜ[k] (1 : k))
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, LinearMap.rTensor_tmul]
    have h := Coalgebra.lTensor_counit_comul (R := k) x.val
    rw [← square K hΔ x, LinearMap.lTensor_map] at h
    exact h

omit [Module.Flat k H] [Module.Flat k K] in
theorem include_product (z : K ⊗[k] K) :
    (LinearMap.mul' k K z : H) =
      LinearMap.mul' k H (TensorProduct.map K.val.toLinearMap K.val.toLinearMap z) := by
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, Subalgebra.coe_add, hx, hy]

/-- The flat-ring form is needed for lattices over valuation rings. Over fields
the finite generation and descent arguments use the Stacks construction directly. -/
@[reducible] noncomputable def hopfAlgebra : HopfAlgebra k K :=
  let _ := restricted K hΔ
  let i := K.val.toLinearMap
  let s := ((HopfAlgebra.antipode k).comp i).codRestrict K.toSubmodule (fun x => hS x x.property)
  { antipode := s
    mul_antipode_rTensor_comul := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (LinearMap.mul' k K (s.rTensor K (coproduct K hΔ x)) : H) =
        algebraMap k H (Coalgebra.counit x.val)
      rw [include_product, LinearMap.map_rTensor]
      have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) x.val
      rw [← square K hΔ x, LinearMap.rTensor_map] at h
      exact h
    mul_antipode_lTensor_comul := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (LinearMap.mul' k K (s.lTensor K (coproduct K hΔ x)) : H) =
        algebraMap k H (Coalgebra.counit x.val)
      rw [include_product, LinearMap.map_lTensor]
      have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) x.val
      rw [← square K hΔ x, LinearMap.lTensor_map] at h
      exact h }

theorem val_comul (x : K) :
    let : HopfAlgebra k K := hopfAlgebra K hΔ hS
    let : Coalgebra k K := (hopfAlgebra K hΔ hS).toBialgebra.toCoalgebra
    Coalgebra.comul (R := k) (x : H) =
      TensorProduct.map (IsScalarTower.toAlgHom k K H).toLinearMap
        (IsScalarTower.toAlgHom k K H).toLinearMap (Coalgebra.comul (R := k) x) :=
  (square K hΔ x).symm

theorem val_counit (x : K) :
    let : HopfAlgebra k K := hopfAlgebra K hΔ hS
    let : Coalgebra k K := (hopfAlgebra K hΔ hS).toBialgebra.toCoalgebra
    Coalgebra.counit (R := k) (x : H) = Coalgebra.counit (R := k) x := rfl

theorem val_antipode (x : K) :
    let : HopfAlgebra k K := hopfAlgebra K hΔ hS
    ((HopfAlgebra.antipode k x : K) : H) = HopfAlgebra.antipode k (x : H) := rfl

end InducedStructure

end SchemeTheory.HopfSubalgebras.ReducedCase
