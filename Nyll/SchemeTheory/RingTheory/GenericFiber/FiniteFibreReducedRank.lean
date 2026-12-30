/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Etale.Field
public import Nyll.SchemeTheory.RingTheory.GenericFiber.FiniteFibreQuotient

/-! # The dimension of the reduced coordinate algebra is bounded by the point count -/

public section

namespace Algebra.FiniteFibre

variable {K A B C : Type*} [Field K] [IsAlgClosed K] [CommRing A] [CommRing B]
  [CommRing C] [Algebra A B] [Algebra K A] [Algebra K B] [Algebra K C] {q : A →ₐ[K] K}

/-- Over an algebraically closed field the evaluations on a finite étale algebra
separate its elements. -/
theorem eval_injective [Algebra.Etale K C] :
    Function.Injective (LinearMap.pi (fun x : C →ₐ[K] K => x.toLinearMap)) := by
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed K C
  intro a b h
  apply e.injective
  funext i
  exact congrFun h ((Pi.evalAlgHom K (fun _ : PrimeSpectrum C => K) i).comp e.toAlgHom)

/-- The quotient algebra has dimension at most the number of points on the original
fibre if those points admit no nonconstant lifts. -/
theorem rank_le_card [Algebra.FiniteType K C] (π : B →ₐ[K] C)
    (hs : Function.Surjective π) (hπ : ∀ a, π (algebraMap A B a) = algebraMap K C (q a))
    [Finite (Points B q K)] (ht : ∀ x : Points B q K, Subsingleton (Lifts x)) :
    Module.finrank K C ≤ Nat.card (Points B q K) := by
  have : Algebra.Etale K C := (etale_of_subsingleton π hs hπ ht).2
  have hi := restrictPoint_injective π hs hπ (D := K)
  have : Finite (C →ₐ[K] K) := Finite.of_injective _ hi
  let : Fintype (C →ₐ[K] K) := Fintype.ofFinite _
  refine le_trans (LinearMap.finrank_le_finrank_of_injective
    (eval_injective (K := K) (C := C))) ?_
  rw [Module.finrank_pi, Fintype.card_eq_nat_card]
  exact Nat.card_le_card_of_injective _ hi

end Algebra.FiniteFibre
