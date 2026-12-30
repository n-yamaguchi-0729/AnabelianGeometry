/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Ideal.Maps
import StacksFrontier.RingTheory.HopfAlgebra.FinitelyGeneratedHopfSubalgebra

/-!
# Antipodes and translations of commutative Hopf algebras

The antipode is involutive, translations are invertible, and they transport augmentation ideals.
-/

@[expose] public section

/-- The antipode of a commutative Hopf algebra is an involution. -/
theorem _root_.HopfAlgebra.antipode_antipode {R : Type*} [CommSemiring R]
    {A : Type*} [CommSemiring A] [HopfAlgebra R A] (a : A) :
    HopfAlgebra.antipode R (HopfAlgebra.antipode R a) = a :=
  HopfAlgebra.antipode_antipode_of_comm a

noncomputable section

open WithConv
open scoped TensorProduct

namespace HopfAlgebra

/-- Extending coefficients on points commutes with convolution. -/
def extendPoint {R H C D : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [CommRing C] [CommRing D] [Algebra R C] [Algebra R D] (f : C →ₐ[R] D) :
    WithConv (H →ₐ[R] C) →* WithConv (H →ₐ[R] D) where
  toFun g := toConv (f.comp g.ofConv)
  map_one' := by
    apply ofConv_injective
    apply AlgHom.ext
    intro x
    exact f.commutes (Coalgebra.counit (R := R) x)
  map_mul' a b := ofConv_injective (AlgHom.comp_convMul_distrib f a b)

namespace Translation

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Multiply the universal point by a constant point on the left. -/
def shift (g : WithConv (H →ₐ[k] k)) : H →ₐ[k] H :=
  (extendPoint (Algebra.ofId k H) g * toConv (AlgHom.id k H)).ofConv

theorem evaluate {C : Type*} [CommRing C] [Algebra k C]
    (x : H →ₐ[k] C) (g : WithConv (H →ₐ[k] k)) :
    x.comp (shift g) = (extendPoint (Algebra.ofId k C) g * toConv x).ofConv := by
  rw [shift, AlgHom.comp_convMul_distrib, ofConv_toConv, AlgHom.comp_id]
  have square : x.comp (extendPoint (Algebra.ofId k H) g).ofConv =
      (extendPoint (Algebra.ofId k C) g).ofConv :=
    AlgHom.ext fun h => x.commutes (g h)
  rw [square, toConv_ofConv]

theorem cancel (a b : WithConv (H →ₐ[k] k)) (h : b * a = 1) :
    (shift a).comp (shift b) = AlgHom.id k H := by
  rw [evaluate]
  unfold shift
  rw [toConv_ofConv, ← mul_assoc, ← map_mul, h, map_one, one_mul, ofConv_toConv]

/-- The algebra automorphism induced by translation by a point. -/
def equivalence (g : WithConv (H →ₐ[k] k)) : H ≃ₐ[k] H :=
  AlgEquiv.ofAlgHom (shift g) (shift g⁻¹)
    (cancel g g⁻¹ (inv_mul_cancel g)) (cancel g⁻¹ g (mul_inv_cancel g))

theorem specialize (x : WithConv (H →ₐ[k] k)) (y : H →ₐ[k] k) :
    y.comp (shift x) = (x * toConv y).ofConv := by
  have h : extendPoint (Algebra.ofId k k) x = x := by
    apply ofConv_injective
    exact AlgHom.ext fun _ => rfl
  rw [evaluate, h]

/-- Contract the tensor product by evaluation at the point. -/
def contract (g : H →ₐ[k] k) : H ⊗[k] H →ₐ[k] H :=
  (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map g (AlgHom.id k H))

theorem apply_shift (g : H →ₐ[k] k) (x : H) :
    shift (toConv g) x = contract g (Coalgebra.comul x) := by
  rw [shift, AlgHom.convMul_apply]
  induction (Coalgebra.comul (R := k) x) using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a b =>
    rw [Algebra.TensorProduct.lift_tmul]
    change algebraMap k H (g a) * b =
      Algebra.TensorProduct.lid k H (Algebra.TensorProduct.map g (AlgHom.id k H) (a ⊗ₜ[k] b))
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, Algebra.smul_def]; rfl

end Translation

open Translation

universe u v

theorem bijective_translate_and_map_mem_and_exists_comp_translate_eq
    {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
    (τ : (H →ₐ[k] k) → (H →ₐ[k] H))
    (hτ : ∀ (g : H →ₐ[k] k) (h : H),
      τ g h = Algebra.TensorProduct.lid k H
        (Algebra.TensorProduct.map g (AlgHom.id k H) (Coalgebra.comul h))) :
    (∀ g, Function.Bijective (τ g)) ∧
    (∀ (K : Subalgebra k H),
      (∀ x ∈ K, Coalgebra.comul (R := k) x ∈
        Submodule.span k {t : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b}) →
      ∀ g, ∀ x ∈ K, τ g x ∈ K) ∧
    (∀ x y : H →ₐ[k] k, ∃ g : H →ₐ[k] k, y = x.comp (τ g)) := by
  have eq (g : H →ₐ[k] k) : τ g = shift (toConv g) :=
    AlgHom.ext fun x => (hτ g x).trans (apply_shift g x).symm
  refine ⟨fun g => ?_, fun K stable g x hx => ?_, fun x y => ?_⟩
  · rw [eq]
    exact (equivalence (toConv g)).bijective
  · have closure : Submodule.span k
        {z : H ⊗[k] H | ∃ a ∈ K, ∃ b ∈ K, z = a ⊗ₜ[k] b} ≤
        K.toSubmodule.comap (contract g).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, _, b, hb, rfl⟩
      change Algebra.TensorProduct.lid k H
        (Algebra.TensorProduct.map g (AlgHom.id k H) (a ⊗ₜ[k] b)) ∈ K
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul]
      exact K.smul_mem hb _
    rw [eq, apply_shift]
    exact closure (stable x hx)
  · refine ⟨(toConv y * (toConv x)⁻¹).ofConv, ?_⟩
    rw [eq, toConv_ofConv, specialize, mul_assoc, inv_mul_cancel, mul_one, ofConv_toConv]

theorem exists_algEquiv_comap_ker_counitAlgHom_eq_ker_algHom
    (K : Type*) [Field K]
    (A : Type*) [CommRing A] [HopfAlgebra K A] (χ : A →ₐ[K] K) :
    ∃ e : A ≃ₐ[K] A,
      (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom).comap e.toRingEquiv.toRingHom
        = RingHom.ker χ.toRingHom := by
  let ε := Bialgebra.counitAlgHom K A
  have hε : toConv ε = 1 := by
    apply ofConv_injective
    exact AlgHom.ext fun _ => rfl
  have eval : ε.comp (shift (toConv χ)) = χ := by
    rw [specialize, hε, mul_one, ofConv_toConv]
  refine ⟨equivalence (toConv χ), ?_⟩
  ext a
  change ε (shift (toConv χ) a) = 0 ↔ χ a = 0
  rw [← AlgHom.comp_apply, eval]

end HopfAlgebra

end
