/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.SeparableDegree
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Geometric conjugate counts of elements in the relative perfection -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Module

variable {M A : Type*} [Field M] [Field A] [Algebra M A] [IsAlgClosed A]

private theorem bound_of_perfectClosure_comp (R : Type*) [Field R] [Algebra R M]
    [FiniteDimensional R M] {x : A} (hx : x ∈ perfectClosure M A) :
    ∃ S : Set A, S.Finite ∧ S.ncard ≤ finrank R M ∧
      ∀ g : RingAut A, (∀ z : R, g (algebraMap M A (algebraMap R M z)) =
        algebraMap M A (algebraMap R M z)) → g x ∈ S := by
  let _ : Algebra R A := Algebra.compHom A (algebraMap R M)
  have : IsScalarTower R M A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let p := ringExpChar M
  have : ExpChar A p := expChar_of_injective_algebraMap (algebraMap M A).injective p
  obtain ⟨n, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).mp hx
  let f (i : M →ₐ[R] A) := (iterateFrobeniusEquiv A p n).symm (i y)
  refine ⟨Set.range f, Set.finite_range _, (Finite.card_range_le f).trans ?_, ?_⟩
  · rw [← Field.finSepDegree_eq_of_isAlgClosed]
    exact Field.finSepDegree_le_finrank R M
  intro g hg
  let u : Gal(A/R) := AlgEquiv.ofCommutes g hg
  refine ⟨u.toAlgHom.comp (IsScalarTower.toAlgHom R M A), ?_⟩
  apply (iterateFrobeniusEquiv A p n).symm_apply_eq.mpr
  change g (algebraMap M A y) = g x ^ p ^ n
  rw [hy, map_pow]

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) A]

/-- Coordinatewise fixing a projection and all constants bounds the number
of conjugates of an element of the perfection by the projection degree. -/
theorem geometric_bound_of_perfectClosure {k : Type*} [Field k] [Finite k] [Algebra k M]
    (s : Set M) [FiniteDimensional (adjoin k s) M] {x : A}
    (hx : x ∈ perfectClosure M A) :
    ∃ S : Set A, S.Finite ∧ S.ncard ≤ finrank (adjoin k s) M ∧
      ∀ g : RingAut A, (∀ z : algebraicClosure (ZMod p) A, g z = z) →
        (∀ y ∈ s, g (algebraMap M A y) = algebraMap M A y) → g x ∈ S := by
  obtain ⟨S, hS, hn, h⟩ := bound_of_perfectClosure_comp (adjoin k s) hx
  refine ⟨S, hS, hn, fun g hg hs ↦ h g ?_⟩
  rintro ⟨z, hz⟩
  change g (algebraMap M A z) = algebraMap M A z
  induction hz using adjoin_induction with
  | mem y hy => exact hs y hy
  | algebraMap a =>
    refine hg ⟨_, mem_algebraicClosure_iff.mpr ?_⟩
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact isAlgebraic_zero
    let u := Units.mk0 a ha
    have ho : a ^ orderOf u = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0] using
        congrArg Units.val (pow_orderOf_eq_one u)
    refine IsAlgebraic.of_pow (orderOf_pos u) ?_
    rw [← map_pow, ← map_pow, ho, map_one, map_one]
    exact isAlgebraic_one
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]

end Nyll.NeukirchUchida.Positive
