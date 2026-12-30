/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Invariant.Profinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Conjugate primes over a common finite place

The action of the Galois group on the algebraic integers is continuous
for their discrete topology. The profinite orbit theorem therefore applies
also when the extension field is an algebraic closure.
-/

public section

namespace Nyll.NeukirchUchida.ArithmeticPlaces

open NumberField IntermediateField
open scoped Pointwise

variable {K A : Type*} [Field K] [Field A] [Algebra K A] [IsGalois K A]

/-- Primes of the absolute integral closure with the same contraction
are conjugate under the Galois group. -/
theorem exists_smul_of_under_eq (P Q : Ideal (𝓞 A)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 K) = Q.under (𝓞 K)) :
    ∃ σ : Gal(A/K), Q = σ • P := by
  let _ : TopologicalSpace (𝓞 A) := ⊥
  have : DiscreteTopology (𝓞 A) := ⟨rfl⟩
  have : ContinuousSMul Gal(A/K) (𝓞 A) := by
    apply continuousSMul_iff_stabilizer_isOpen.mpr
    intro x
    convert stabilizer_isOpen_of_isIntegral (K := K) (x : A) using 1
    ext σ
    exact (RingOfIntegers.eq_iff (x := σ • x) (y := x)).symm
  have : SMulCommClass Gal(A/K) (𝓞 K) (𝓞 A) := by
    constructor
    intro σ x y
    apply RingOfIntegers.ext
    change σ (algebraMap K A (x : K) * (y : A)) = algebraMap K A (x : K) * σ (y : A)
    rw [map_mul, σ.commutes]
  have : Algebra.IsInvariant (𝓞 K) (𝓞 A) Gal(A/K) := by
    constructor
    intro x hx
    have hm : (x : A) ∈ (⊥ : IntermediateField K A) := by
      rw [← InfiniteGalois.fixedField_bot, mem_fixedField_iff]
      exact fun σ _ ↦ congrArg RingOfIntegers.val (hx σ)
    obtain ⟨y, hy⟩ := mem_bot.mp hm
    have hi : IsIntegral ℤ y := IsIntegral.tower_bot (algebraMap K A).injective
      (by rw [hy]; exact x.property)
    exact ⟨⟨y, hi⟩, RingOfIntegers.ext hy⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite P Q h

end Nyll.NeukirchUchida.ArithmeticPlaces
