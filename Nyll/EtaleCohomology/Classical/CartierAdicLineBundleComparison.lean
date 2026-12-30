/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.Adic
public import Nyll.EtaleCohomology.Classical.CartierAdicCycleClass
public import Nyll.EtaleCohomology.Classical.CartierCycleAdditivity
public import Nyll.EtaleCohomology.Classical.ConstantRootsOfUnityNaturality
public import Nyll.SchemeTheory.Divisors.CartierProducts
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Additivity of finite, integral and rational adic Cartier classes
-/

@[expose] public section

noncomputable section

universe u

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct
open EtaleCohomology.Classical

namespace EtaleCohomology

variable {K : Type u} [Field K] [IsAlgClosed K]
  {X : Scheme.{u}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

/-- Multiplication of actual Cartier ideals adds their original finite
cycle classes. -/
theorem finiteEffectiveCartierCycleClass_mul
    (n : ℕ) (D E : Scheme.EffectiveCartierDivisor X) :
    finiteEffectiveCartierCycleClass c ℓ hℓ n ⟨D.val * E.val, D.property.mul E.property⟩ =
      finiteEffectiveCartierCycleClass c ℓ hℓ n D +
        finiteEffectiveCartierCycleClass c ℓ hℓ n E := by
  let e := finiteLevelKummerCohomologyEquiv c ℓ hℓ n 2
  apply e.injective
  exact (finiteEffectiveCartierCycleClass_kummer c ℓ hℓ n
    ⟨D.val * E.val, D.property.mul E.property⟩).trans
      ((effectiveCartierCycleClass_mul D E (pow_pos (Fact.out : ℓ.Prime).pos (n + 1))
        (etaleKummerExponentUnit_of_base c
          (by simpa only [Nat.cast_pow] using hℓ.pow (n + 1)))).trans
        ((congrArg₂
          (fun a b : Sheaf.H.{u} (etaleRootsOfUnitySheaf X (ℓ ^ (n + 1))) 2 => a + b)
          (finiteEffectiveCartierCycleClass_kummer c ℓ hℓ n D).symm
          (finiteEffectiveCartierCycleClass_kummer c ℓ hℓ n E).symm).trans
          (e.map_add (finiteEffectiveCartierCycleClass c ℓ hℓ n D)
            (finiteEffectiveCartierCycleClass c ℓ hℓ n E)).symm))

/-- The actual integral Cartier family is additive under multiplication
of the original ideals. -/
theorem integralEffectiveCartierCycleClass_mul
    (D E : Scheme.EffectiveCartierDivisor X) :
    integralEffectiveCartierCycleClass c ℓ hℓ ⟨D.val * E.val, D.property.mul E.property⟩ =
      integralEffectiveCartierCycleClass c ℓ hℓ D +
        integralEffectiveCartierCycleClass c ℓ hℓ E := by
  apply ellAdicCohomology_ext X ℓ 2
  intro n
  exact (integralEffectiveCartierCycleClass_projection c ℓ hℓ
    ⟨D.val * E.val, D.property.mul E.property⟩ n).trans
      ((finiteEffectiveCartierCycleClass_mul c ℓ hℓ n D E).trans
        ((congrArg₂ (fun a b : finiteLevelCohomology X ℓ n 2 => a + b)
          (integralEffectiveCartierCycleClass_projection c ℓ hℓ D n).symm
          (integralEffectiveCartierCycleClass_projection c ℓ hℓ E n).symm).trans
          (map_add (ellAdicProjection X ℓ 2 n)
            (integralEffectiveCartierCycleClass c ℓ hℓ D)
            (integralEffectiveCartierCycleClass c ℓ hℓ E)).symm))

/-- Actual rational scalar extension retains Cartier addition. -/
theorem rationalEffectiveCartierCycleClass_mul
    (D E : Scheme.EffectiveCartierDivisor X) :
    rationalEffectiveCartierCycleClass c ℓ hℓ ⟨D.val * E.val, D.property.mul E.property⟩ =
      rationalEffectiveCartierCycleClass c ℓ hℓ D +
        rationalEffectiveCartierCycleClass c ℓ hℓ E := by
  exact (congrArg (fun x : ellAdicCohomology X ℓ 2 => (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x)
    (integralEffectiveCartierCycleClass_mul c ℓ hℓ D E)).trans
      (TensorProduct.tmul_add (R := ℤ_[ℓ]) (1 : ℚ_[ℓ])
        (integralEffectiveCartierCycleClass c ℓ hℓ D)
        (integralEffectiveCartierCycleClass c ℓ hℓ E))

end EtaleCohomology
