/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.TensorProduct.Pi

/-! # The coordinate Hopf algebra of a finite constant group -/

@[expose] public section

noncomputable section

open Algebra.TensorProduct TensorProduct WithConv

namespace FiniteGroupFunctions

variable (R G : Type*) [CommSemiring R] [Fintype G]

/-- Coefficients of a tensor of functions, with the right argument indexed first. -/
def tensorCoeffs : ((G → R) ⊗[R] (G → R)) ≃ₐ[R] (G → G → R) := by
  classical
  exact Algebra.TensorProduct.piScalarRight R R (G → R) G

@[simp] theorem tensorCoeffs_tmul (f g : G → R) (a b : G) :
    tensorCoeffs R G (f ⊗ₜ[R] g) b a = f a * g b := by
  classical
  rw [tensorCoeffs, Algebra.TensorProduct.piScalarRight_tmul_apply]
  exact mul_comm _ _

/-- Coefficients of a tensor of three functions, in reverse order of tensor factors. -/
def tripleCoeffs :
    (((G → R) ⊗[R] (G → R)) ⊗[R] (G → R)) ≃ₐ[R] (G → G → G → R) := by
  classical
  exact (Algebra.TensorProduct.piScalarRight R R ((G → R) ⊗[R] (G → R)) G).trans
    (AlgEquiv.piCongrRight fun _ => tensorCoeffs R G)

@[simp] theorem tripleCoeffs_tmul (z : (G → R) ⊗[R] (G → R)) (h : G → R) (a b c : G) :
    tripleCoeffs R G (z ⊗ₜ[R] h) c b a = tensorCoeffs R G z b a * h c := by
  classical
  simp only [tripleCoeffs, AlgEquiv.trans_apply, AlgEquiv.piCongrRight_apply,
    Algebra.TensorProduct.piScalarRight_tmul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_comm _ _

local notation "F" => G → R

theorem tripleCoeffs_assoc_symm_tmul (f : F) (z : F ⊗[R] F) (a b c : G) :
    tripleCoeffs R G ((Algebra.TensorProduct.assoc R R R F F F).symm (f ⊗ₜ[R] z)) c b a =
      f a * tensorCoeffs R G z c b := by
  induction z using TensorProduct.inductionOn with
  | tmul g h =>
    simp only [Algebra.TensorProduct.assoc_symm_tmul, tripleCoeffs_tmul, tensorCoeffs_tmul,
      mul_assoc]
  | add z₁ z₂ h₁ h₂ => simp only [tmul_add, map_add, Pi.add_apply, h₁, h₂, mul_add]

section Monoid

variable [Monoid G]

/-- Pullback of functions along multiplication, viewed in the tensor square. -/
def multiplyPullback : F →ₐ[R] (F ⊗[R] F) :=
  (tensorCoeffs R G).symm.toAlgHom.comp <|
    AlgHom.pi fun b => AlgHom.pi fun a => Pi.evalAlgHom R (fun _ : G => R) (a * b)

/-- Evaluation at the identity element. -/
def identityEval : F →ₐ[R] R := Pi.evalAlgHom R (fun _ : G => R) 1

@[simp] theorem tensorCoeffs_multiplyPullback (f : F) (a b : G) :
    tensorCoeffs R G (multiplyPullback R G f) b a = f (a * b) := by
  change tensorCoeffs R G ((tensorCoeffs R G).symm _) b a = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem tripleCoeffs_map_comul_id (z : F ⊗[R] F) (a b c : G) :
    tripleCoeffs R G (Algebra.TensorProduct.map (multiplyPullback R G) (AlgHom.id R F) z) c b a =
      tensorCoeffs R G z c (a * b) := by
  induction z using TensorProduct.inductionOn with
  | tmul f g => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tripleCoeffs_tmul,
      tensorCoeffs_multiplyPullback, tensorCoeffs_tmul]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]

theorem tripleCoeffs_map_id_comul (z : F ⊗[R] F) (a b c : G) :
    tripleCoeffs R G ((Algebra.TensorProduct.assoc R R R F F F).symm
      (Algebra.TensorProduct.map (AlgHom.id R F) (multiplyPullback R G) z)) c b a =
      tensorCoeffs R G z (b * c) a := by
  induction z using TensorProduct.inductionOn with
  | tmul f g => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      tripleCoeffs_assoc_symm_tmul, tensorCoeffs_multiplyPullback, tensorCoeffs_tmul]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]

theorem lid_map_counit_id (z : F ⊗[R] F) (a : G) :
    Algebra.TensorProduct.lid R F
      (Algebra.TensorProduct.map (identityEval R G) (AlgHom.id R F) z) a =
        tensorCoeffs R G z a 1 := by
  induction z using TensorProduct.inductionOn with
  | tmul f g => simp only [identityEval, Algebra.TensorProduct.map_tmul, Pi.evalAlgHom_apply,
      AlgHom.coe_id, id_eq, Algebra.TensorProduct.lid_tmul, Pi.smul_apply, smul_eq_mul,
      tensorCoeffs_tmul]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]

theorem rid_map_id_counit (z : F ⊗[R] F) (a : G) :
    Algebra.TensorProduct.rid R R F
      (Algebra.TensorProduct.map (AlgHom.id R F) (identityEval R G) z) a =
        tensorCoeffs R G z 1 a := by
  induction z using TensorProduct.inductionOn with
  | tmul f g => simp only [identityEval, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      Pi.evalAlgHom_apply, Algebra.TensorProduct.rid_tmul, Pi.smul_apply, smul_eq_mul, mul_comm,
      tensorCoeffs_tmul]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]

/-- The functions on a finite monoid form a bialgebra by pulling back
multiplication and evaluating at the identity. -/
scoped instance instBialgebra : Bialgebra R F := by
  refine Bialgebra.ofAlgHom (multiplyPullback R G) (identityEval R G) ?_ ?_ ?_
  · apply AlgHom.ext
    intro f
    apply (Algebra.TensorProduct.assoc R R R F F F).symm.injective
    apply (tripleCoeffs R G).injective
    funext c b a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
      tripleCoeffs_map_comul_id, tripleCoeffs_map_id_comul, tensorCoeffs_multiplyPullback,
      mul_assoc]
  · apply AlgHom.ext
    intro f
    apply (Algebra.TensorProduct.lid R F).injective
    funext a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
      lid_map_counit_id, tensorCoeffs_multiplyPullback, one_mul]
  · apply AlgHom.ext
    intro f
    apply (Algebra.TensorProduct.rid R R F).injective
    funext a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
      rid_map_id_counit, tensorCoeffs_multiplyPullback, mul_one]

open scoped FiniteGroupFunctions

@[simp] theorem tensorCoeffs_comul (f : F) (a b : G) :
    tensorCoeffs R G (Coalgebra.comul (R := R) f) b a = f (a * b) := by
  exact tensorCoeffs_multiplyPullback R G f a b

@[simp] theorem counit_apply (f : F) : Coalgebra.counit (R := R) f = f 1 := by
  change identityEval R G f = f 1
  rfl

variable {S : Type*} [CommSemiring S] [Algebra R S]

/-- Evaluation at a group element followed by the chosen scalar extension. -/
def evalHom (a : G) : F →ₐ[R] S :=
  (Algebra.ofId R S).comp (Pi.evalAlgHom R (fun _ : G => R) a)

omit [Monoid G] in
theorem lift_evalHom_evalHom (z : F ⊗[R] F) (a b : G) :
    Algebra.TensorProduct.lift (evalHom (S := S) R G a) (evalHom (S := S) R G b)
      (fun _ _ => Commute.all _ _) z = algebraMap R S (tensorCoeffs R G z b a) := by
  induction z using TensorProduct.inductionOn with
  | tmul f g => simp only [evalHom, lift_tmul, AlgHom.coe_comp, Function.comp_apply,
      Pi.evalAlgHom_apply, Algebra.ofId_apply, tensorCoeffs_tmul, map_mul]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]

/-- Evaluations on the constant group multiply by the convolution law. -/
def evalMonoidHom : G →* WithConv (F →ₐ[R] S) where
  toFun a := toConv (evalHom R G a)
  map_one' := by
    apply WithConv.ext
    apply AlgHom.ext
    intro f
    change algebraMap R S (f 1) = (1 : WithConv (F →ₐ[R] S)) f
    rw [AlgHom.convOne_apply, counit_apply]
  map_mul' a b := by
    apply WithConv.ext
    apply AlgHom.ext
    intro f
    change algebraMap R S (f (a * b)) =
      (toConv (evalHom (S := S) R G a) * toConv (evalHom (S := S) R G b)) f
    rw [AlgHom.convMul_apply, lift_evalHom_evalHom, tensorCoeffs_comul]

@[simp] theorem evalMonoidHom_apply (a : G) (f : F) :
    evalMonoidHom (S := S) R G a f = algebraMap R S (f a) := by
  change evalHom (S := S) R G a f = algebraMap R S (f a)
  rfl

end Monoid

section Group

variable [Group G]

/-- Pullback of functions along group inversion. -/
def invertPullback : F →ₐ[R] F :=
  AlgHom.pi fun a => Pi.evalAlgHom R (fun _ : G => R) a⁻¹

theorem lift_invertPullback_id (z : F ⊗[R] F) (a : G) :
    Algebra.TensorProduct.lift (invertPullback R G) (AlgHom.id R F)
      (fun _ _ => Commute.all _ _) z a = tensorCoeffs R G z a a⁻¹ := by
  induction z using TensorProduct.inductionOn with
  | tmul f g => simp only [invertPullback, lift_tmul, AlgHom.coe_id, id_eq, Pi.mul_apply,
      AlgHom.pi_apply, Pi.evalAlgHom_apply, tensorCoeffs_tmul]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]

theorem lift_id_invertPullback (z : F ⊗[R] F) (a : G) :
    Algebra.TensorProduct.lift (AlgHom.id R F) (invertPullback R G)
      (fun _ _ => Commute.all _ _) z a = tensorCoeffs R G z a⁻¹ a := by
  induction z using TensorProduct.inductionOn with
  | tmul f g => simp only [invertPullback, lift_tmul, AlgHom.coe_id, id_eq, Pi.mul_apply,
      AlgHom.pi_apply, Pi.evalAlgHom_apply, tensorCoeffs_tmul]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]

/-- Inversion supplies the antipode on the coordinate bialgebra
of a finite constant group. -/
scoped instance instHopfAlgebra : HopfAlgebra R F := by
  refine HopfAlgebra.ofAlgHom (invertPullback R G) ?_ ?_
  · apply AlgHom.ext
    intro f
    funext a
    change _ = f 1
    rw [AlgHom.comp_apply, lift_invertPullback_id, Bialgebra.comulAlgHom_apply,
      tensorCoeffs_comul, inv_mul_cancel]
  · apply AlgHom.ext
    intro f
    funext a
    change _ = f 1
    rw [AlgHom.comp_apply, lift_id_invertPullback, Bialgebra.comulAlgHom_apply,
      tensorCoeffs_comul, mul_inv_cancel]

end Group

end FiniteGroupFunctions
