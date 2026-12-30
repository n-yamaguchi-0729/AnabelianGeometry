/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.Coalgebra.Basic
import StacksFrontier.RingTheory.Coalgebra.LocallyFinite

/-!
# Relative local finiteness of coalgebras

The Stacks theorem gives a finite-dimensional subcoalgebra in the ambient space.
To intersect it with a given comultiplication-stable subspace, split the quotient
map on the image of the finite-dimensional subcoalgebra.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace AbelianVarieties.NOSProofs
namespace Reduction_Support_CommutativeAlgebra_CoalgebraExistsFiniteDimensionalLeComulMemSpan.S17Tb0

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C]

theorem exists_dual_family {ι : Type*} [DecidableEq ι]
    (e : ι → C) (he : LinearIndependent k e) :
    ∃ ψ : ι → Module.Dual k C, ∀ i j, ψ i (e j) = if i = j then 1 else 0 := by
  obtain ⟨s, left⟩ := (Finsupp.linearCombination k e).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp he)
  refine ⟨fun i => (FunLike.evalLinearMap k _ i).comp s, fun i j => ?_⟩
  have eq := DFunLike.congr_fun left (Finsupp.single j 1)
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, LinearMap.id_apply] at eq
  change s (e j) i = _
  rw [eq, Finsupp.single_apply]

end Reduction_Support_CommutativeAlgebra_CoalgebraExistsFiniteDimensionalLeComulMemSpan.S17Tb0
end AbelianVarieties.NOSProofs

namespace Coalgebra

variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C]

private theorem intersectionMap (D K : Submodule k C) :
    ∃ p : C →ₗ[k] C, (∀ y ∈ K, p y = y) ∧ ∀ y ∈ D, p y ∈ D ⊓ K := by
  let q := K.mkQ.comp D.subtype
  obtain ⟨s, split⟩ := Module.projective_lifting_property q.rangeRestrict
    (LinearMap.id : q.range →ₗ[k] q.range) q.surjective_rangeRestrict
  obtain ⟨r, extend⟩ := s.exists_extend
  let p := LinearMap.id - D.subtype.comp (r.comp K.mkQ)
  refine ⟨p, ?_, ?_⟩
  · intro y hy
    change y - ↑(r (K.mkQ y)) = y
    rw [show K.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero K).mpr hy, map_zero,
      Submodule.coe_zero, sub_zero]
  · intro y hy
    let z : D := ⟨y, hy⟩
    have recover : q (r (q z)) = q z := by
      have first : r (q z) = s (q.rangeRestrict z) :=
        DFunLike.congr_fun extend (q.rangeRestrict z)
      rw [first]
      exact congrArg Subtype.val (DFunLike.congr_fun split (q.rangeRestrict z))
    change y - ↑(r (q z)) ∈ D ⊓ K
    refine ⟨D.sub_mem hy (r (q z)).property, (Submodule.Quotient.mk_eq_zero K).mp ?_⟩
    change K.mkQ (y - ↑(r (q z))) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr recover.symm

theorem exists_finiteDimensional_le_comul_mem_span
    {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (K : Submodule k C)
    (hK : ∀ x ∈ K, Coalgebra.comul (R := k) x ∈
      Submodule.span k {t : C ⊗[k] C | ∃ a ∈ K, ∃ b ∈ K, t = a ⊗ₜ[k] b})
    (x : C) (hx : x ∈ K) :
    ∃ D : Submodule k C, D ≤ K ∧ FiniteDimensional k ↥D ∧ x ∈ D ∧
      ∀ y ∈ D, Coalgebra.comul (R := k) y ∈
        Submodule.span k {t : C ⊗[k] C | ∃ a ∈ D, ∃ b ∈ D, t = a ⊗ₜ[k] b} := by
  obtain ⟨D, finite, mem, stable⟩ := exists_finiteDimensional_subcoalgebra_mem (k := k) x
  obtain ⟨p, fixed, into⟩ := intersectionMap D K
  let T := D ⊓ K
  have le : T ≤ D := inf_le_left
  have small : Module.Finite k T :=
    Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
  refine ⟨T, inf_le_right, small, ⟨mem, hx⟩, ?_⟩
  intro y hy
  let f := TensorProduct.map p p
  have invariant : f (comul (R := k) y) = comul (R := k) y := by
    apply sub_eq_zero.mp
    change comul (R := k) y ∈ LinearMap.ker (f - LinearMap.id)
    refine Submodule.span_le.mpr ?_ (hK y hy.2)
    rintro _ ⟨a,ha,b,hb,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, LinearMap.id_apply]
    simp only [f, TensorProduct.map_tmul, fixed a ha, fixed b hb, sub_self]
  rw [← invariant]
  obtain ⟨t, ht⟩ := stable y hy.1
  rw [← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [f, TensorProduct.map_tmul, Submodule.coe_subtype]
    exact Submodule.subset_span ⟨_, into a a.property, _, into b b.property, rfl⟩
  | add u v hu hv =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hu hv

end Coalgebra
