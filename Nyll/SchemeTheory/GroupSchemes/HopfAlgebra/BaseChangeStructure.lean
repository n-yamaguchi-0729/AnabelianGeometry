/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Comparison of Hopf operations under scalar extension -/

@[expose] public section

open scoped TensorProduct

namespace HopfAlgebra

variable {R K A : Type*} [CommRing R] [CommRing K] [Algebra R K]
variable [CommRing A] [HopfAlgebra R A]

/-- The integral comultiplication agrees with the canonical tensor comparison
at each element with denominator one. -/
theorem comul_one_tmul (a : A) :
    Coalgebra.comul (R := K) (1 ⊗ₜ[R] a : K ⊗[R] A) =
      TensorProduct.AlgebraTensorModule.distribBaseChange R K A A
        (1 ⊗ₜ[R] Coalgebra.comul (R := R) a) := by
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  generalize Coalgebra.comul (R := R) a = z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
  | add x y hx hy =>
    simp only [TensorProduct.tmul_add, map_add, hx, hy]

theorem antipode_one_tmul (a : A) :
    antipode K (1 ⊗ₜ[R] a : K ⊗[R] A) = 1 ⊗ₜ[R] antipode R a := by
  rw [TensorProduct.antipode_def, TensorProduct.AlgebraTensorModule.map_tmul, antipode_one]

open WithConv

section Points

variable (R K A L : Type*) [CommRing R] [CommRing K] [Algebra R K]
variable [CommRing A] [HopfAlgebra R A] [CommRing L] [Algebra R L] [Algebra K L]
variable [IsScalarTower R K L]

/-- The usual scalar extension equivalence on affine group-valued points
preserves the actual convolution multiplication. -/
def scalarExtensionPointsEquiv :
    WithConv ((K ⊗[R] A) →ₐ[K] L) ≃* WithConv (A →ₐ[R] L) where
  toEquiv := (WithConv.equiv _).trans
    ((Algebra.TensorProduct.liftEquivRight R K A L).symm.trans (WithConv.equiv _).symm)
  map_mul' x y := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro a
    let xR := (Algebra.TensorProduct.liftEquivRight R K A L).symm x.ofConv
    let yR := (Algebra.TensorProduct.liftEquivRight R K A L).symm y.ofConv
    change (x * y) (1 ⊗ₜ[R] a) = (toConv xR * toConv yR) a
    rw [AlgHom.convMul_apply, AlgHom.convMul_apply, comul_one_tmul]
    generalize Coalgebra.comul (R := R) a = z
    induction z using TensorProduct.inductionOn with
    | tmul b c =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      rfl
    | add b c hb hc => simp only [TensorProduct.tmul_add, map_add, hb, hc]

@[simp] theorem scalarExtensionPointsEquiv_apply
    (x : WithConv ((K ⊗[R] A) →ₐ[K] L)) (a : A) :
    scalarExtensionPointsEquiv R K A L x a = x (1 ⊗ₜ[R] a) := rfl

end Points

end HopfAlgebra
