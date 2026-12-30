/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import StacksFrontier.AlgebraicGeometry.TensorPowers.Monoidal

/-!
# Tensor powers of module sheaves

Tensor powers start at the unit, adjoin one tensor factor at a time, and carry
the canonical degree-one comparison.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Natural tensor powers from the Stacks construction for Tag 01CU. -/
def tensorPow (L : X.Modules) : ℕ → X.Modules :=
  Stacks.TensorPowers.natTensorPow L

@[simp] theorem tensorPow_zero (L : X.Modules) : L.tensorPow 0 = 𝟙_ X.Modules :=
  Stacks.TensorPowers.natTensorPow_zero L

@[simp] theorem tensorPow_succ (L : X.Modules) (n : ℕ) : L.tensorPow (n + 1) = L.tensorPow n ⊗ L :=
  Stacks.TensorPowers.natTensorPow_succ L n

/-- Transport an initial comparison along successive right tensorings. -/
def compareTensorPowers (F : ℕ → X.Modules) (T : ℕ → X.Modules) (factor : X.Modules)
    (initial : F 0 ≅ T 0)
    (step : ∀ d, F (d + 1) ≅ F d ⊗ factor)
    (lift : ∀ d, (F d ≅ T d) → (F d ⊗ factor ≅ T (d + 1))) :
    ∀ d, F d ≅ T d :=
  Nat.rec (motive := fun d => F d ≅ T d) initial
    (fun d iso => step d ≪≫ lift d iso)

/-- Addition of degrees for a fixed left power. -/
def tensorPowAdd (L : X.Modules) (m : ℕ) :
    (n : ℕ) → (L.tensorPow m ⊗ L.tensorPow n ≅ L.tensorPow (m + n)) :=
  compareTensorPowers (fun n => L.tensorPow m ⊗ L.tensorPow n) (fun n => L.tensorPow (m + n)) L
    (ρ_ _) (fun n => (α_ _ (L.tensorPow n) L).symm)
    (fun _ iso => whiskerRightIso iso L)

/-- The degrees act multiplicatively on isomorphism classes by taking powers of L. -/
def tensorPowClass (L : X.Modules) : Multiplicative ℕ →* Skeleton X.Modules where
  toFun n := toSkeleton (L.tensorPow n.toAdd)
  map_one' := rfl
  map_mul' m n := by
    rw [← Skeleton.toSkeleton_tensorObj]
    exact toSkeleton_eq_toSkeleton_iff.mpr ⟨(tensorPowAdd L m.toAdd n.toAdd).symm⟩

/-- Evaluate the degree homomorphism at the n-th power of its generator. -/
theorem toSkeleton_tensorPow (L : X.Modules) (n : ℕ) :
    toSkeleton (L.tensorPow n) = toSkeleton L ^ n := by
  have generator : tensorPowClass L (Multiplicative.ofAdd 1) = toSkeleton L :=
    toSkeleton_eq_toSkeleton_iff.mpr ⟨Stacks.TensorPowers.oneIso L L⟩
  have degree : Multiplicative.ofAdd n = Multiplicative.ofAdd (1 : ℕ) ^ n := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_id, mul_one]
  change tensorPowClass L (Multiplicative.ofAdd n) = _
  rw [degree, map_pow, generator]

end AlgebraicGeometry.Scheme.Modules

end
