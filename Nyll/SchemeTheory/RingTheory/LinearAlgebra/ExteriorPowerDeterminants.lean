/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Norm.Defs
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerTopBasis

/-! Endomorphisms act on the top exterior power by their determinants. -/

@[expose] public section

namespace exteriorPower

/-- The top exterior power of an endomorphism is scalar multiplication by its determinant. -/
theorem map_apply_eq_det_smul {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι A M) {n : ℕ} (hn : Fintype.card ι = n)
    (f : M →ₗ[A] M) (x : ⋀[A]^n M) :
    map n f x = LinearMap.det f • x := by
  let b' := b.reindex (Fintype.equivFinOfCardEq hn)
  have hx : x ∈ Submodule.span A {ιMulti A n b'} := by
    rw [Stacks.ExteriorPower.span_ιMulti_eq_top b']
    trivial
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
  rw [← hr, map_smul, Stacks.ExteriorPower.map_ιMulti_eq_det_smul b' b' f,
    LinearMap.det_toMatrix, smul_comm]

/-- Applying an endomorphism to the entries of a top exterior product scales it by its
determinant. -/
theorem iotaMulti_comp_eq_det_smul {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (b : Module.Basis (Fin n) A M) (f : M →ₗ[A] M) (m : Fin n → M) :
    ιMulti A n (f ∘ m) = LinearMap.det f • ιMulti A n m := by
  rw [← map_apply_ιMulti]
  exact map_apply_eq_det_smul b (Fintype.card_fin n) f _

/-- On the top exterior power, multiplication by an element acts by its algebra norm. -/
theorem map_mulLeft_apply_eq_norm_smul {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι A B) {n : ℕ} (hn : Fintype.card ι = n)
    (x : B) (w : ⋀[A]^n B) :
    map n (LinearMap.mulLeft A x) w = Algebra.norm A x • w := by
  rw [map_apply_eq_det_smul b hn, Algebra.norm_apply]
  rfl

end exteriorPower
