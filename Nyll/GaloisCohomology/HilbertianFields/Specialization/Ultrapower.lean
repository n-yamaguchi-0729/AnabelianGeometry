/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Evaluation at a tuple in an ultrapower

Fields of germs at ultrafilters combine finite sets of specialization
requirements. Polynomial evaluation is computed coordinate by coordinate.
-/

@[expose] public section

namespace HilbertianFields

open Filter

variable {I : Type*} {K E : Type*} [Field K] [Field E] {ι : Type*}

noncomputable section

/-- Scalars act on germs by their constant representatives. -/
scoped instance (priority := low) germAlgebra [Algebra K E] {l : Filter I} :
    Algebra K (Germ l E) where
  algebraMap := (Germ.coeRingHom l).comp ((Pi.constRingHom I E).comp (algebraMap K E))
  commutes' _ _ := mul_comm _ _
  smul_def' a b := by
    induction b using Germ.inductionOn with
    | _ f =>
      change ((a • f : I → E) : Germ l E) =
        ((fun i : I => algebraMap K E a * f i : I → E) : Germ l E)
      simp only [Algebra.smul_def, Pi.mul_def, Pi.algebraMap_apply]

/-- Constant scalar towers act compatibly on the ultrapower. -/
scoped instance (priority := low) germTower [Algebra K E] {F : Type*} [Field F]
    [Algebra F K] [Algebra F E] [IsScalarTower F K E] {l : Filter I} :
    IsScalarTower F K (Germ l E) :=
  IsScalarTower.of_algebraMap_eq fun a =>
    congrArg (fun z : E => (z : Germ l E)) (IsScalarTower.algebraMap_apply F K E a)

/-- The image of a tuple of specializations in a field of germs. -/
def germTuple (D : Ultrafilter I) (x : I → ι → K) : ι → Germ D.toFilter K :=
  fun i => Germ.coeRingHom D.toFilter fun j => x j i

/-- The constant extension of a field embedding to ultrapowers. -/
def germMap (D : Ultrafilter I) [Algebra K E] :
    Germ D.toFilter K →ₐ[K] Germ D.toFilter E where
  toFun := Germ.map (algebraMap K E)
  map_one' := by
    change (↑(fun _ : I => algebraMap K E 1) : Germ D.toFilter E) = 1
    simp only [map_one]
    rfl
  map_zero' := by
    change (↑(fun _ : I => algebraMap K E 0) : Germ D.toFilter E) = 0
    simp only [map_zero]
    rfl
  map_mul' a b := by
    induction a using Germ.inductionOn with
    | _ f =>
      induction b using Germ.inductionOn with
      | _ g =>
        simp only [← Germ.coe_mul, Germ.map_coe, Function.comp_def, Pi.mul_apply, map_mul]
        rfl
  map_add' a b := by
    induction a using Germ.inductionOn with
    | _ f =>
      induction b using Germ.inductionOn with
      | _ g =>
        simp only [← Germ.coe_add, Germ.map_coe, Function.comp_def, Pi.add_apply, map_add]
        rfl
  commutes' _ := rfl

variable (D : Ultrafilter I)

/-- Extending scalars commutes with taking a tuple of germs. -/
theorem germMap_tuple [Algebra K E] (x : I → ι → K) :
    germMap (K := K) (E := E) D ∘ germTuple D x =
      germTuple D (fun j => algebraMap K E ∘ x j) := rfl

/-- Multivariate evaluation in an ultrapower is pointwise evaluation. -/
theorem aeval_germTuple (x : I → ι → K) (p : MvPolynomial ι K) :
    MvPolynomial.aeval (germTuple D x) p =
      Germ.coeRingHom D.toFilter (fun j => MvPolynomial.eval (x j) p) := by
  let f : MvPolynomial ι K →+* I → K := RingHom.pi fun j => MvPolynomial.eval (x j)
  have he : (MvPolynomial.aeval (germTuple D x) (R := K)).toRingHom =
      (Germ.coeRingHom D.toFilter).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.aeval _ (MvPolynomial.C c) =
        Germ.coeRingHom D.toFilter (fun j => MvPolynomial.eval (x j) (MvPolynomial.C c))
      simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]
      rfl
    · intro i
      change MvPolynomial.aeval _ (MvPolynomial.X i) =
        Germ.coeRingHom D.toFilter (fun j => MvPolynomial.eval (x j) (MvPolynomial.X i))
      simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X]
      rfl
  exact DFunLike.congr_fun he p

/-- Nonvanishing in the ultrapower is nonvanishing on a set of the ultrafilter. -/
theorem germ_ne_zero_iff (f : I → K) :
    Germ.coeRingHom D.toFilter f ≠ 0 ↔ ∀ᶠ j in D.toFilter, f j ≠ 0 :=
  (not_congr Germ.coe_eq).trans Ultrafilter.eventually_not.symm

/-- Avoidance of every fixed hypersurface gives algebraic independence. -/
theorem algebraicIndependent_germTuple_iff (x : I → ι → K) :
    AlgebraicIndependent K (germTuple D x) ↔
      ∀ p : MvPolynomial ι K, p ≠ 0 → ∀ᶠ j in D.toFilter, MvPolynomial.eval (x j) p ≠ 0 := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  apply forall_congr'
  intro p
  rw [← not_imp_not, aeval_germTuple, ← germ_ne_zero_iff D (fun j => MvPolynomial.eval (x j) p)]

end

end HilbertianFields
