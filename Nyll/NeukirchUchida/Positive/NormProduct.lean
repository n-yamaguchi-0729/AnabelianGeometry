/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Simultaneous norm products for possibly inseparable extensions -/

public section

namespace Nyll.NeukirchUchida.Positive

open IntermediateField Module

variable (R K A : Type*) [Field R] [Field K] [Field A]
    [Algebra R K] [Algebra R A] [FiniteDimensional R K] [IsAlgClosed A]

/-- The embeddings in a norm product can be chosen simultaneously in one finite
extension even when the original extension is not separable. Raising to a
characteristic power puts the argument into its separable subfield. -/
theorem norm_product_power (p : ℕ) [ExpChar R p] :
    ∃ (E : IntermediateField R A) (_ : FiniteDimensional R E)
      (σ : (separableClosure R K →ₐ[R] A) → K →ₐ[R] E),
      ∀ x : K, ∃ m d : ℕ, algebraMap R E (Algebra.norm R x) ^ p ^ m =
        (∏ i, σ i x) ^ d := by
  classical
  let S := separableClosure R K
  let E := normalClosure R K A
  choose f hf using fun i : S →ₐ[R] A ↦
    IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := K) i
  let σ (i : S →ₐ[R] A) : K →ₐ[R] E :=
    (f i).codRestrict E.toSubalgebra fun x ↦ (f i).fieldRange_le_normalClosure ⟨x, rfl⟩
  refine ⟨E, inferInstance, σ, fun x ↦ ?_⟩
  obtain ⟨m, z, hz⟩ := IsPurelyInseparable.pow_mem S p x
  refine ⟨m, p ^ m * finrank S K, ?_⟩
  have h : Algebra.norm R x ^ p ^ m = Algebra.norm R z ^ finrank S K := by
    rw [← map_pow, ← hz, ← Algebra.norm_norm (S := S), Algebra.norm_algebraMap, map_pow]
  apply (algebraMap E A).injective
  rw [← map_pow, ← IsScalarTower.algebraMap_apply R E A, h, map_pow,
    Algebra.norm_eq_prod_embeddings R A, map_pow, pow_mul, map_prod]
  apply congrArg (fun y : A ↦ y ^ finrank S K)
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  change i z = (f i x) ^ p ^ m
  rw [← map_pow, ← hz]
  exact (DFunLike.congr_fun (hf i) z).symm

end Nyll.NeukirchUchida.Positive
