/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.SemilinearDifferenceSurjective
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.CharP.Frobenius

/-!
# Frobenius minus identity on finite-dimensional vector spaces

A basis reduces any Frobenius-semilinear endomorphism to the arbitrary matrix polynomial
already proved surjective. No bijectivity, ordinary condition, or chosen Frobenius-fixed
basis is assumed.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinSchreierTheory

universe u v

variable {K : Type u} [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Frobenius minus identity is surjective on every finite-dimensional space over
an algebraically closed field, even if Frobenius itself has a nontrivial kernel. -/
theorem semilinear_sub_id_surjective (F : V →ₛₗ[frobenius K p] V) :
    Function.Surjective (fun v => F v - v) := by
  let b := Module.finBasis K V
  let n := Module.finrank K V
  let A : Fin n → Fin n → K := fun i j => b.equivFun (F (b j)) i
  have hcoord (x : Fin n → K) :
      b.equivFun (F (b.equivFun.symm x) - b.equivFun.symm x) =
        matrixFrobeniusDifference p A x := by
    rw [map_sub, LinearEquiv.apply_symm_apply, Module.Basis.equivFun_symm_apply,
      map_sum, map_sum]
    funext i
    simp only [map_smulₛₗ, frobenius_def, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, matrixFrobeniusDifference, A]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  intro v
  obtain ⟨x, hx⟩ := AlgebraicGeometry.GroupSchemes.matrixFrobeniusDifference_surjective
    n p (CharP.cast_eq_zero K p) A (b.equivFun v)
  refine ⟨b.equivFun.symm x, b.equivFun.injective ?_⟩
  exact (hcoord x).trans hx

end ArtinSchreierTheory
