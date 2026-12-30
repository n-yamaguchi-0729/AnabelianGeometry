/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Convolution powers modulo the square of an ideal -/

@[expose] public section

open WithConv

namespace AlgHom

variable {R A B : Type*} [CommRing R] [Semiring A] [Bialgebra R A]
variable [CommRing B] [Algebra R B]

/-- A convolution power of a point near the identity agrees, to first order,
with the corresponding integer multiple of its displacement from the identity. -/
theorem convPow_apply_sub_nsmul_mem_sq (J : Ideal B) (f : A →ₐ[R] B)
    (hf : ∀ x, f x - algebraMap R B (Coalgebra.counit x) ∈ J) (n : ℕ) (x : A) :
    (toConv f ^ n) x - algebraMap R B (Coalgebra.counit x) -
      n • (f x - algebraMap R B (Coalgebra.counit x)) ∈ J ^ 2 := by
  let q := Ideal.Quotient.mkₐ R (J ^ 2)
  let D := WithConv (A →ₗ[R] B ⧸ J ^ 2)
  let F : D := q.convPostcomp (C := A) (toConv f.toLinearMap)
  let L : D := F - 1
  have hL (y : A) : L y = q (f y - algebraMap R B (Coalgebra.counit y)) := by
    rw [map_sub, q.commutes]
    change q (f y) - (1 : D) y =
      q (f y) - algebraMap R (B ⧸ J ^ 2) (Coalgebra.counit y)
    rw [LinearMap.convOne_apply]
  have hLmul (y z : A) : L y * L z = 0 := by
    rw [hL, hL, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hf y) (hf z))
  have hLsq : L * L = 0 := by
    apply WithConv.ext
    apply LinearMap.ext
    intro y
    change (L * L) y = 0
    rw [(Coalgebra.Repr.arbitrary R y).convMul_apply]
    exact Finset.sum_eq_zero fun i _ => hLmul _ _
  have hF : F = 1 + L := by
    change F = 1 + (F - 1)
    abel
  have hpower (m : ℕ) : (1 + L) ^ m = 1 + m • L := by
    induction m with
    | zero => simp only [pow_zero, zero_nsmul, add_zero]
    | succ m ih =>
      have hzero : (m • L) * L = 0 := by
        rw [nsmul_eq_mul, mul_assoc, hLsq, mul_zero]
      rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, hzero, add_zero, succ_nsmul]
      abel
  have heval := congrArg (fun g : D => g x) ((congrArg (fun g : D => g ^ n) hF).trans (hpower n))
  change (q.convPostcomp (C := A) (toConv f.toLinearMap) ^ n) x =
    (1 : D) x + n • L x at heval
  rw [← map_pow, ← AlgHom.toLinearMap_convPow (toConv f) n] at heval
  change q ((toConv f ^ n) x) = (1 : D) x + n • L x at heval
  rw [hL, LinearMap.convOne_apply, ← q.commutes, ← map_nsmul, ← map_add] at heval
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (_ - _ - _) = 0
  rw [map_sub, map_sub, heval, map_add]
  abel

end AlgHom

namespace Bialgebra

variable {R A B : Type*} [CommRing R] [CommRing A] [Bialgebra R A]
variable [CommRing B] [Algebra R B]

/-- On functions in the augmentation ideal, multiplication of a point by a natural number
acts modulo the square of every ideal in which that point reduces to the identity. -/
theorem convPow_apply_sub_nsmul_mem_sq_of_mem_ker_counit
    (J : Ideal B) (f : A →ₐ[R] B)
    (hf : ∀ y ∈ RingHom.ker (counitAlgHom R A).toRingHom, f y ∈ J)
    (n : ℕ) {x : A} (hx : x ∈ RingHom.ker (counitAlgHom R A).toRingHom) :
    (toConv f ^ n) x - n • f x ∈ J ^ 2 := by
  have hnear (y : A) : f y - algebraMap R B (Coalgebra.counit y) ∈ J := by
    have hy : y - algebraMap R A (Coalgebra.counit y) ∈
        RingHom.ker (counitAlgHom R A).toRingHom := by
      change counitAlgHom R A (y - algebraMap R A (Coalgebra.counit y)) = 0
      simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
        counitAlgHom_apply, sub_self]
    simpa only [map_sub, f.commutes] using hf _ hy
  have hx0 : Coalgebra.counit (R := R) x = 0 := hx
  simpa only [hx0, map_zero, sub_zero] using f.convPow_apply_sub_nsmul_mem_sq J hnear n x

/-- Pullback by multiplication by `n` acts on the augmentation ideal modulo its square
as multiplication by `n`. -/
theorem convPow_id_apply_sub_nsmul_mem_ker_counit_sq
    (n : ℕ) {x : A} (hx : x ∈ RingHom.ker (counitAlgHom R A).toRingHom) :
    (toConv (AlgHom.id R A) ^ n) x - n • x ∈
      (RingHom.ker (counitAlgHom R A).toRingHom) ^ 2 := by
  exact convPow_apply_sub_nsmul_mem_sq_of_mem_ker_counit _ (AlgHom.id R A)
    (fun _ hy => hy) n hx

end Bialgebra
